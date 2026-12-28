import Test262EvalResultProbe

/-!
Global declarations are pre-instantiated. Every probe sees the bindings and objects left by the previous one, and the assertion count is positive and exact. The accepted program ends in a successful check, including a catch in the abrupt case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

inductive Operand where
  | value (atom : Atom)
  | new (object : Allocation)
  deriving Lean.ToExpr

def Operand.eval (s : State) : Operand → Option (V × State)
  | .new a => some (s.make a)
  | .value atom => do pure (← atom.eval s,s)

inductive Command where
  | declare (name : Slot) (value : Option Operand)
  | set (name : Slot) (value : Operand)
  | test (p : Probe)
  deriving Lean.ToExpr

def Command.strings : Command → Bool
  | .test p => p.strings
  | _ => false

def Command.count : Command → Nat
  | .test _ => 1
  | _ => 0

def count : List Command → Nat
  | [] => 0
  | cmd :: tail => cmd.count + count tail

def prepare (s : State) : List Command → Option State
  | [] => some s
  | .declare name _ :: rest => do prepare (← s.declare name false) rest
  | _ :: rest => prepare s rest

def put (s : State) (name : Slot) (value : Operand) : Option State := do
  let (v,t) ← value.eval s
  t.assign name v

def execute (strings caller : Bool) (s : State) :
    List Command → Option (List Observation × State)
  | [] => some ([],s)
  | .declare _ none :: rest => execute strings caller s rest
  | .declare name (some rhs) :: rest | .set name rhs :: rest => do
    execute strings caller (← put s name rhs) rest
  | .test p :: rest => do
    let (o,t) ← probe strings caller p s
    let (os,u) ← execute strings caller t rest
    pure (o :: os,u)

inductive Sequence (strings caller : Bool) :
    State → List Command → List Observation → State → Prop
  | done : Sequence strings caller s [] [] s
  | bare : Sequence strings caller s rest os t →
      Sequence strings caller s (.declare x none :: rest) os t
  | assigned : put s name rhs = some u → Sequence strings caller u rest os t →
      Sequence strings caller s (.set name rhs :: rest) os t
  | declared : put s name rhs = some u → Sequence strings caller u rest os t →
      Sequence strings caller s (.declare name (some rhs) :: rest) os t
  | test : Probed strings caller p s o u → Sequence strings caller u rest os t →
      Sequence strings caller s (.test p :: rest) (o :: os) t

variable {strings caller : Bool} {s t : State} {cmds : List Command} {os : List Observation}

theorem sequence_iff :
    execute strings caller s cmds = some (os,t) ↔ Sequence strings caller s cmds os t := by
  constructor
  · induction cmds generalizing s os with
    | nil => intro ok; cases ok; exact .done
    | cons cmd rest ih =>
      cases cmd with
      | declare name value =>
        cases value with
        | none => exact fun ok => .bare (ih ok)
        | some rhs =>
          intro ok
          obtain ⟨u,h,ok⟩ := unpack ok
          exact .declared h (ih ok)
      | set name rhs =>
        intro ok
        obtain ⟨u,h,ok⟩ := unpack ok
        exact .assigned h (ih ok)
      | test p =>
        intro ok
        obtain ⟨⟨o,u⟩,h,ok⟩ := unpack ok
        obtain ⟨⟨events,v⟩,next,ok⟩ := unpack ok
        cases ok
        exact .test (probe_iff.mp h) (ih next)
  · intro ok
    induction ok with
    | done => rfl
    | bare _ ih => exact ih
    | assigned h _ ih | declared h _ ih => exact repack h ih
    | test h _ ih => exact repack (probe_iff.mpr h) (repack ih rfl)

theorem Sequence.counted (ok : Sequence strings caller s cmds os t) :
    os.length = count cmds := by
  induction ok with
  | done => rfl
  | bare _ ih | assigned _ _ ih | declared _ _ ih =>
    simp only [count,Command.count,Nat.zero_add,ih]
  | test _ _ ih => simp only [count,Command.count,List.length_cons,ih,Nat.add_comm]

theorem Sequence.effect (ok : Sequence strings caller s cmds os t) {o : Observation}
    (seen : o ∈ os) : ∃ p before after, Command.test p ∈ cmds ∧ Probed strings caller p before o after := by
  induction ok with
  | done => cases seen
  | bare _ ih | assigned _ _ ih | declared _ _ ih =>
    obtain ⟨p,a,b,member,step⟩ := ih seen
    exact ⟨p,a,b,List.Mem.tail _ member,step⟩
  | test first _ ih =>
    cases seen with
    | head => exact ⟨_,_,_,.head _,first⟩
    | tail _ member =>
      obtain ⟨p,a,b,h,step⟩ := ih member
      exact ⟨p,a,b,List.Mem.tail _ h,step⟩

structure Program where
  commands : List Command
  deriving Lean.ToExpr

def Program.canCompile (program : Program) := program.commands.any Command.strings

def Program.run (p : Program) (caller : Bool) : Option (List Observation × State) := do
  let start ← prepare {} p.commands
  execute p.canCompile caller start p.commands

structure Observed (caller : Bool) (p : Program) (os : List Observation) (t : State) : Prop where
  setup : ∃ s, prepare {} p.commands = some s ∧ Sequence p.canCompile caller s p.commands os t
  countExact : os.length = count p.commands
  positive : 0 < os.length

def check (caller : Bool) (p : Program) : Bool :=
  match p.run caller with
  | none => false
  | some (events,_) => decide (0 < events.length)

theorem run_iff {p : Program} :
    p.run caller = some (os,t) ↔
      ∃ start, prepare {} p.commands = some start ∧ Sequence p.canCompile caller start p.commands os t := by
  constructor
  · intro ok
    obtain ⟨start,h,ok⟩ := unpack ok
    exact ⟨start,h,sequence_iff.mp ok⟩
  · rintro ⟨start,h,ok⟩
    exact repack h (sequence_iff.mpr ok)

theorem check_iff {p : Program} :
    check caller p = true ↔ ∃ events after, Observed caller p events after := by
  constructor
  · intro ok
    unfold check at ok
    cases h : p.run caller with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨events,after⟩ := pair
      rw [h] at ok
      obtain ⟨start,ready,seq⟩ := run_iff.mp h
      exact ⟨events,after,⟨start,ready,seq⟩,seq.counted,of_decide_eq_true ok⟩
  · rintro ⟨events,after,ok⟩
    rw [check,run_iff.mpr ok.setup]
    exact decide_eq_true ok.positive

end JsProof.Test262.EvalResult

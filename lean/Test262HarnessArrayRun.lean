import Test262HarnessArrayCatch

/-!
The command evaluator threads one heap through declarations, spread
and comparison. The checked trace records either a genuine pass or the
outcome of the relevant handler. No empty test program is accepted.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Command where
  | shared
  | declare (name : Name) (value : Operand)
  | spreadArgs
  | assertion (test : Test) (expect : Expect)
  deriving Lean.ToExpr

def Command.observes : Command → Bool
  | .assertion .. => true
  | _ => false

def share (s : State) : Option State := do
  guard s.shared.isNone
  let (i,h) := s.heap.allocate HarnessSelf.plain
  return {s with heap := h, shared := some (.object i)}

def step (strict : Bool) (s : State) : Command → Option State
  | .shared => share s
  | .declare k x => do
    let (.ref r,t) ← input s x | none
    t.register k r
  | .spreadArgs => invoke s
  | .assertion p expect => do
    let (answer,t) ← compare s p
    let h ← checkOutcome strict t.heap expect answer
    return {t with heap := h}

inductive Step (strict : Bool) (s : State) : Command → State → Prop where
  | shared : share s = some t → Step strict s .shared t
  | declared : input s x = some (.ref r,t) → t.register k r = some u →
      Step strict s (.declare k x) u
  | spreadArgs : invoke s = some t → Step strict s .spreadArgs t
  | checked : compare s p = some (answer,t) → Observed strict t.heap h expect answer →
      Step strict s (.assertion p expect) {t with heap := h}

theorem step_sound {strict s c t} (ok : step strict s c = some t) : Step strict s c t := by
  cases c with
  | shared => exact .shared ok
  | spreadArgs => exact .spreadArgs ok
  | declare k x =>
    rw [step] at ok
    obtain ⟨⟨v,h⟩,hit,res⟩ := unpack ok
    cases v <;> try cases res
    exact .declared hit res
  | assertion p expect =>
    rw [step] at ok
    obtain ⟨⟨a,h⟩,hit,res⟩ := unpack ok
    obtain ⟨u,yes,eq⟩ := unpack res
    cases eq
    exact .checked hit (observed yes)

abbrev Program := List Command

def run (strict : Bool) : State → Program → Option State
  | s,[] => some s
  | s,c::cs => do run strict (← step strict s c) cs

inductive Executes (strict : Bool) : State → Program → State → Prop where
  | done : Executes strict s [] s
  | next : Step strict s c t → Executes strict t cs u → Executes strict s (c::cs) u

theorem run_sound {strict s p u} (ok : run strict s p = some u) : Executes strict s p u := by
  induction p generalizing s with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨t,hit,res⟩ := unpack ok
    exact .next (step_sound hit) (ih res)

def approved (p : Program) :=
  p.any Command.observes && (run false {} p).isSome && (run true {} p).isSome

theorem verified_run {p} (ok : approved p = true) (strict : Bool) :
    p.any Command.observes = true ∧ ∃ t, Executes strict {} p t := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,?_⟩
  have valid : (run strict {} p).isSome = true := by
    cases strict
    · exact ok.1.2
    · exact ok.2
  cases h : run strict {} p with
  | none => rw [h] at valid; cases valid
  | some t => exact ⟨t,run_sound h⟩

theorem assertion_pass {strict s p u} (ok : Step strict s (.assertion p .returns) u) :
    compare s p = some (.pass,u) := by
  cases ok with
  | @checked _ answer t h _ run obs =>
    cases answer with
    | fail => cases obs
    | pass =>
      change t.heap = h at obs
      subst h
      exact run

end JsProof.Test262.HarnessArray

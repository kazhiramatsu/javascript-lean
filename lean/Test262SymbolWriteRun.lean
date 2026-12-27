import Test262SymbolWriteLaws

/-! A Script may alternate any number of assignments and observational
assertions. The result of each write is related to the ordinary-object
operation for every interpretation of the current registry. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolWrite
open Objects SymbolPrototype
open SymbolRegistryScript (State Entry)
open Values (Datum)

structure Write where
  member : Member
  rhs : Datum
  expect : Expect
  deriving Repr, Lean.ToExpr

def Write.after (s : State) (w : Write) : State :=
  match w.expect with
  | .ignore => s
  | _ => s.count

theorem environment (s : State) (w : Write) :
    (w.after s).env = s.env ∧ (w.after s).history = s.history ∧ (w.after s).log = s.log := by
  unfold Write.after
  split <;> exact ⟨rfl,rfl,rfl⟩

def Write.Proved (strict : Bool) (s : State) (t : Symbols.Token) (w : Write) :=
  ∀ prior, ∃ i, t.resolve (Symbols.replay prior s.history) = some i ∧
    ∀ call : Calls Slots,
      Objects.Set call (withBox i) wrapperId w.member.key (.primitive w.rhs) (.symbol i) 2
        (.normal false,withBox i) ∧
      ∃ out, assignment strict call i w.member (.primitive w.rhs) = some (out,withBox i) ∧
        w.expect.Satisfied w.rhs out

theorem write_correct (w : Write) (s : State) (t : Symbols.Token)
    (ready : t.known s.history = true) (valid : w.expect.check strict w.rhs = true) :
    w.Proved strict s t := by
  intro prior
  obtain ⟨i,hit⟩ := Symbols.token_available prior ready
  exact ⟨i,hit,fun call =>
    ⟨denied call i _ _,_,keeps_object strict call i _ _,expects w.expect valid⟩⟩

inductive Command where
  | write (w : Write)
  | test (q : SymbolMethod.Statement)
  deriving Repr, Lean.ToExpr

def Command.writes : Command → Bool
  | .write _ => true
  | _ => false

structure Program where
  name : String
  input : SymbolRegistryScript.Expr
  commands : List Command
  deriving Repr, Lean.ToExpr

def step (strict : Bool) (name : String) (s : State) : Command → Option State
  | .test q => SymbolMethod.step s q
  | .write w => do
    let (.ok (.token t),u) ← SymbolRegistryScript.eval s (.localVar name) | none
    if t.known u.history && w.expect.check strict w.rhs then return w.after u else none

inductive Step (strict : Bool) (name : String) (s : State) : Command → State → Prop where
  | test : SymbolMethod.step s q = some u → Step strict name s (.test q) u
  | write : SymbolRegistryScript.eval s (.localVar name) = some (.ok (.token t),u) →
      w.Proved strict u t → Step strict name s (.write w) (w.after u)

theorem sound_step (ok : step strict name s cmd = some u) : Step strict name s cmd u := by
  cases cmd with
  | test => exact .test ok
  | write w =>
    rw [step] at ok
    obtain ⟨⟨res,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases res with
    | error => cases rest
    | ok v =>
      cases v with
      | token x =>
        dsimp only at rest
        split at rest
        next valid =>
          cases rest
          rw [Bool.and_eq_true] at valid
          exact .write read (write_correct _ _ _ valid.1 valid.2)
        next => cases rest
      | _ => cases rest

def execute (strict : Bool) (name : String) : List Command → State → Option State
  | [],s => some s
  | cmd :: rest,s => (step strict name s cmd).bind (execute strict name rest)

inductive Runs (strict : Bool) (name : String) : List Command → State → State → Prop where
  | nil : Runs strict name [] s s
  | cons : Step strict name s cmd t → Runs strict name rest t u → Runs strict name (cmd :: rest) s u

theorem runs (ok : execute strict name cmds s = some u) : Runs strict name cmds s u := by
  induction cmds generalizing s with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,first,after⟩ := Assign.bind_some_iff.mp ok
    exact .cons (sound_step first) (ih after)

def run (strict : Bool) (p : Program) :=
  (SymbolRegistryScript.step {} (.bind p.name p.input)).bind (execute strict p.name p.commands)

def check (strict : Bool) (p : Program) :=
  match run strict p with
  | none => false
  | some s => p.commands.any Command.writes && decide (0 < s.assertions) && s.log.all Entry.valid

structure Verified (strict : Bool) (p : Program) : Prop where
  writes : p.commands.any Command.writes = true
  execution : ∃ t s, SymbolRegistryScript.Step {} (.bind p.name p.input) t ∧
    Runs strict p.name p.commands t s ∧ 0 < s.assertions ∧
    ∀ prior, Symbols.Earlier prior → Symbols.Interprets prior s.history ∧
      BigIntMethod.Visits (Entry.Agrees prior) s.log

theorem verified (ok : check strict p = true) : Verified strict p := by
  rw [check] at ok
  cases hit : run strict p with
  | none => rw [hit] at ok;cases ok
  | some s =>
    rw [hit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨t,start,after⟩ := Assign.bind_some_iff.mp hit
    exact ⟨ok.1.1,t,s,SymbolRegistryScript.step_iff.mp start,runs after,ok.1.2,
      fun _ earlier => ⟨Symbols.interprets earlier _,SymbolRegistryScript.replay_all earlier ok.2⟩⟩

end JsProof.Test262.SymbolWrite

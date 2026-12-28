import Test262IteratorStreamCommands

/-!
A source is evaluated in two distinct fresh realms. Ordinary callback
this conversion depends on the surrounding Script mode. All observations
and side effects must agree with the source in each mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def execute (s : State) : List Cmd → Option State
  | [] => some s
  | cmd::more => do execute (← run s cmd) more

inductive Steps : State → List Cmd → State → Prop
  | nil : Steps s [] s
  | next : Step s t cmd → Steps t rest z → Steps s (cmd::rest) z

def startState (strict : Bool) : State := ⟨{strict},initial⟩

def Program.run (p : Program) (strict : Bool) := execute (startState strict) p.body
def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && (p.run false).isSome && (p.run true).isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers strict : Bool) (p : Program) :=
  p.helper = helpers ∧ ∃ z, Steps (startState strict) p.body z

variable {h z : State} {cmds : List Cmd} {p : Program} {helpers strict : Bool}

theorem steps_iff : execute h cmds = some z ↔ Steps h cmds z := by
  constructor
  · intro ok
    induction cmds generalizing h with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ rest => exact repack (step_iff.mpr first) rest

theorem run_iff : p.run strict = some z ↔ Steps (startState strict) p.body z := steps_iff

theorem run_success : (p.run strict).isSome = true ↔ ∃ z, Steps (startState strict) p.body z := by
  constructor
  · intro ok
    cases ran : p.run strict with
    | none => rw [ran] at ok;cases ok
    | some z => exact ⟨z,run_iff.mp ran⟩
  · rintro ⟨_,ok⟩
    rw [run_iff.mpr ok];rfl

theorem accept_iff : p.accept helpers = true ↔ ∀ mode, Passed helpers mode p := by
  constructor
  · intro ok mode
    obtain ⟨rest,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hit,a⟩ := Bool.and_eq_true_iff.mp rest
    refine ⟨of_decide_eq_true hit,?_⟩
    cases mode with
    | false => exact run_success.mp a
    | true => exact run_success.mp b
  · intro both
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (both false).1,run_success.mpr (both false).2⟩,run_success.mpr (both true).2⟩

theorem separate (ok : p.both = true) : p.helpers = false := by
  have hit := (accept_iff.mp ok false).1
  rw [Program.helpers,Program.accept,hit];rfl

theorem Steps.unique (a : Steps h cmds z) {z'} (b : Steps h cmds z') : z = z' :=
  Option.some.inj ((steps_iff.mpr a).symm.trans (steps_iff.mpr b))

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked mode⟩
end JsProof.Test262.IteratorStream

import Test262KeyedCombineCommands

/-!
Every accepted script has a declarative execution. No result follows
from failure of syntax, evaluation or the step budget. The profile with
compareArray and the profile without it are disjoint by construction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def execute (s : State) : List Cmd → Option State
  | [] => some s
  | cmd::more => do execute (← run s cmd) more

inductive Steps : State → List Cmd → State → Prop
  | nil : Steps s [] s
  | next : Step s t cmd → Steps t rest z → Steps s (cmd::rest) z

def start : State := {heap := KeyedRecord.realm}

def Program.run (p : Program) : Option State := execute start p.body
def Program.accept (helpers : Bool) (p : Program) := decide (p.helper = helpers) && p.run.isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.helper = helpers ∧ ∃ t, Steps start p.body t

variable {h z : State} {cmds : List Cmd} {p : Program} {helpers : Bool}

theorem steps_sound (ok : execute h cmds = some z) : Steps h cmds z := by
  induction cmds generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := unpack ok
    exact .next (step_sound first) (ih rest)

theorem accept_sound (ok : p.accept helpers = true) : Passed helpers p := by
  obtain ⟨helper,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true helper,?_⟩
  cases hit : p.run with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨_,steps_sound hit⟩

theorem separate (ok : p.both = true) : p.helpers = false := by
  have eq := (accept_sound ok).1
  unfold Program.helpers Program.accept
  rw [eq];rfl

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.KeyedCombine

import Test262KeyedRequestCommands

/-!
A Script claim includes the final environment, insertion events and
a derivation for every statement. Strict-only probes do not give a
claim for code executing with sloppy callback receiver substitution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)


def execute (s : State) : List Cmd → Option State
  | [] => some s
  | cmd::more => do execute (← run s cmd) more

inductive Steps : State → List Cmd → State → Prop
  | nil : Steps s [] s
  | next : Step s t cmd → Steps t rest z → Steps s (cmd::rest) z

def Program.run (p : Program) : Option State := execute {} p.body
variable {h z : State} {cmds : List Cmd} {p : Program}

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


inductive Use where
  | bare
  | strictOnly
  deriving DecidableEq

def modeFor (p : Program) : Use := if p.strict then .strictOnly else .bare

def Program.accept (use : Use) (p : Program) :=
  decide (modeFor p = use) && p.run.isSome

def Program.both := Program.accept .bare
def Program.strictOnly := Program.accept .strictOnly

def Passed (use : Use) (p : Program) (z : State) :=
  modeFor p = use ∧ Steps {} p.body z

variable {use other : Use}

theorem check_iff : p.accept use = true ↔ ∃ t, Passed use p t := by
  constructor
  · intro ok
    obtain ⟨flags,ran⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : p.run with
    | none => rw [hit] at ran;cases ran
    | some => exact ⟨_,of_decide_eq_true flags,steps_iff.mp hit⟩
  · rintro ⟨t,flags,ran⟩
    have hit : p.run = some t := steps_iff.mpr ran
    rw [Program.accept,hit,decide_eq_true flags];rfl

theorem Passed.unique {t} (a : Passed use p z) (b : Passed other p t) : use = other ∧ z = t :=
  ⟨a.1.symm.trans b.1,Option.some.inj ((steps_iff.mpr a.2).symm.trans (steps_iff.mpr b.2))⟩

theorem strict_receiver (a : Passed use p z) (h : p.strict = true) : use = .strictOnly := by
  rw [← a.1,modeFor,h];rfl

def Pass (use : Use) (strict : Bool) (effective : String) : Prop :=
  (use = .strictOnly → strict = true) ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ (∃ z, Passed use p z)

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (ordinary : use ≠ .strictOnly) (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨fun no => False.elim (ordinary no),ts,p,lexedWith lexAll bind comment lex mode,read,
    check_iff.mp checked⟩

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass .strictOnly true (script true src) :=
  ⟨fun _ => rfl,ts,p,lexedWith lexAll bind comment lex true,read,check_iff.mp checked⟩
end JsProof.Test262.KeyedRequest

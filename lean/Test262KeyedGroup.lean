import Test262KeyedGroupRun

/-!
Separate evidence for helper-free Scripts, Scripts using compareArray,
and strict-only callback receiver checks. Grouping requires nonempty,
fully consumed source and all observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)


inductive Use where
  | bare
  | arrays
  | strictOnly
  deriving DecidableEq

def modeFor (p : Program) : Option Use :=
  if p.strict then
    if p.helper then none else some .strictOnly
  else if p.helper then some .arrays else some .bare

def Program.accept (use : Use) (p : Program) :=
  decide (modeFor p = some use) && decide (p.body.isEmpty = false) && (run p.body).isSome

def Program.both := Program.accept .bare
def Program.helpers := Program.accept .arrays
def Program.strictOnly := Program.accept .strictOnly

def Passed (use : Use) (p : Program) :=
  modeFor p = some use ∧ p.body.isEmpty = false ∧ ∀ x, x ∈ p.body → Satisfied x

variable {use other : Use} {p : Program}

theorem accept_sound (ok : p.accept use = true) : Passed use p := by
  obtain ⟨flags,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mode,ne⟩ := Bool.and_eq_true_iff.mp flags
  refine ⟨of_decide_eq_true mode,of_decide_eq_true ne,run_sound ?_⟩
  cases hit : run p.body with
  | none => rw [hit] at ran;cases ran
  | some => rfl

theorem unique_helper (a : p.accept use = true) (b : p.accept other = true) : use = other :=
  Option.some.inj ((accept_sound a).1.symm.trans (accept_sound b).1)

theorem strict_receiver (a : Passed use p) (h : p.strict = true) :
    p.helper = false ∧ use = .strictOnly := by
  have ok := a.1
  rw [modeFor,h,ite_eq_left rfl] at ok
  cases helper : p.helper <;> rw [helper] at ok <;> cases ok
  exact ⟨rfl,rfl⟩

def Pass (use : Use) (strict : Bool) (effective : String) : Prop :=
  (use = .strictOnly → strict = true) ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed use p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (ordinary : use ≠ .strictOnly) (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨fun no => False.elim (ordinary no),ts,p,lexedWith lexAll bind comment lex mode,read,
    accept_sound checked⟩

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass .strictOnly true (script true src) :=
  ⟨fun _ => rfl,ts,p,lexedWith lexAll bind comment lex true,read,accept_sound checked⟩
end JsProof.Test262.KeyedGroup

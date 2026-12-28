import Test262IteratorMembersLength

/-!
Each complete source selects an executable helper check or a
directly proved accessor call. The proposition binds the captured
source, helper requirements, execution and final world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)

def Program.run : Program → Option Memory
  | .check s q => inspect s q
  | .getter => some (fromSpecies newThis.2).2
  | .accessor => some deleted
  | .length v n => lengthTest v n

def Complete (z : Memory) : Program → Prop
  | .check s q => inspect s q = some z ∧ Probed s q z
  | .getter => Called z
  | .accessor => Accessor z
  | .length v n => lengthTest v n = some z ∧ Trial v n z

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Memory}

theorem run_iff : p.run = some z ↔ Complete z p := by
  cases p with
  | check => exact ⟨fun h => ⟨h,inspected h⟩,fun h => h.1⟩
  | length => exact ⟨fun h => ⟨h,checked_length h⟩,fun h => h.1⟩
  | getter => exact ⟨fun h => by cases h;exact returned, fun h => congrArg some h.final.symm⟩
  | accessor => exact ⟨fun h => by cases h;exact tested, fun h => congrArg some h.final.symm⟩

theorem Complete.unique {w} (one : Complete z p) (two : Complete w p) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨helper,t,run_iff.mp ran⟩
  · rintro ⟨helper,t,done⟩
    exact ⟨helper,by rw [run_iff.mpr done];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.IteratorMembers

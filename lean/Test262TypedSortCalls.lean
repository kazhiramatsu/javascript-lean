import Test262TypedSortCallsRead
import Test262TypedSortCallsVisit

/-!
Diagnostic profile only. Quantify over all allowed schedules satisfying
the explicit nonempty and array-length conditions. The empty schedule
is a simultaneous negative control for each accepted source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
open TypedSpan (Every every)

def verify (p : Program) :=
  decide (p.input ≠ [] ∧ p.input.length ≤ 10) && p.mode.verify p.input &&
    sortable p && (p.family.elements true).all (front p)

structure Diagnostic (strict : Bool) (p : Program) : Prop where
  possible : ∃ qs, Admitted p qs
  empty : Allowed p.input [] ∧ ¬Checked p.mode strict []
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => Run p e f le strict)
      (p.family.elements half)) (TypedCtorNew.options true flags)

theorem verified {p : Program} (ok : verify p = true) (strict : Bool) :
    Diagnostic strict p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Values.checked_all] at ok
  obtain ⟨⟨⟨⟨nonempty,small⟩,mode⟩,sorts⟩,init⟩ := ok
  refine ⟨possible p nonempty,⟨(fun _ h => by cases h),fails_empty _ _⟩,
    fun flags off half le => every (fun f mem => TypedArrayFamily.visits_iff.mpr ?_)⟩
  intro e present
  have seen := ((Family.admitted _ _ _).mp present).1
  exact run small (init e ((Family.admitted _ _ _).mpr ⟨seen,.inl rfl⟩)) mode sorts off mem le strict

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Diagnostic strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked mode⟩
end JsProof.Test262.TypedSortCalls

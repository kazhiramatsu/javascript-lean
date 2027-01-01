import FlowAsyncIteratorThisSequence
import Test262AsyncIteratorThis

/-! The certificate selects a strictness mode. Source binding, fragment
boundaries, and the names established before each mapper are unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThisComposition
open AsyncIteratorThis
open AsyncIteratorConstruct (Active World Event unit delivered)
open AsyncIteratorConstructComposition (Action ready pull write finish)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body items cs, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some cs ∧ Sequence mode cs

theorem pass_iff {mode : Bool} {effective : String} :
    Pass mode effective ↔ AsyncIteratorThis.Pass mode effective := by
  constructor
  · rintro ⟨h,b,is,cs,src,ok,spells,parsed,run⟩
    exact ⟨h,b,is,cs,src,ok,spells,parsed,sequence_iff.mp run⟩
  · rintro ⟨h,b,is,cs,src,ok,spells,parsed,run⟩
    exact ⟨h,b,is,cs,src,ok,spells,parsed,sequence_iff.mpr run⟩

theorem pass {src header body : String} {mode : Bool} (snapshot : Certificate body mode)
    (bind : src = header ++ body) (comment : headerOK header = true) :
    Pass mode (script mode src) :=
  pass_iff.mpr (AsyncIteratorThis.pass snapshot bind comment)

end JsProof.Test262.AsyncIteratorThisComposition

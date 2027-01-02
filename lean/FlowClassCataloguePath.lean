import FlowClassOrdinaryLookup
import FlowClassLinearFallback
import FlowClassInspectThen
import Test262AccessorCatalogueAccess

/-! Evaluate a standard path by repeated ordinary prototype searches.
    Accessor slots and missing members are outside this data path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.AccessorCatalogue.PathFlow
open Objects (Heap Key ObjectId)
open GeneratorMeta (V key)
open Flow.Linear (effect machine sequence effect_of_implements)
open Flow.OrdinaryAccess (lookup lookup_iff)
variable {S : Type}

abbrev Code (S : Type) := Flow.Linear.Code (Heap S)

def field (i : ObjectId) (k : Key) : Code S V :=
  (Flow.OrdinaryAccess.lookup i k 4).bind fun
    | some ⟨_,.data v ..⟩ => .done v
    | _ => .blocked "a data property is required"

theorem field_effect (h : Heap S) (i k) :
    Flow.Linear.Query.Reads h (field i k) (data h i k) := by
  rw [Flow.Linear.Query.Reads,field,sequence,
    effect_of_implements (Flow.OrdinaryAccess.lookup_iff i k 4),data]
  cases Objects.search h i k 4 with
  | none => rfl
  | some hit =>
    rcases hit with _|⟨_,_|_⟩ <;> rfl

def obtain (gl : ObjectId) : IntrinsicType.Path → Code S V
  | .global name => field gl (key name)
  | .field name k => (field gl (key name)).bind fun
      | .object i => field i (key k)
      | _ => .blocked "missing base"
  | .member name k => (field gl (key name)).bind fun
      | .object i => (field i (key "prototype")).bind fun
        | .object j => field j (key k)
        | _ => .blocked "missing prototype"
      | _ => .blocked "missing constructor"

theorem obtain_effect (h : Heap S) (gl p) :
    Flow.Linear.Query.Reads h (obtain gl p) (resolve h gl p) := by
  cases p with
  | global => exact field_effect ..
  | field =>
    rw [obtain,resolve]
    apply (field_effect h _ _).bind
    intro v
    cases v <;> try rfl
    exact field_effect ..
  | member =>
    rw [obtain,resolve]
    apply (field_effect h _ _).bind
    intro v
    cases v <;> try rfl
    apply (field_effect h _ _).bind
    intro w
    cases w <;> try rfl
    exact field_effect ..

theorem resolved_iff {h t : Heap S} {gl p v} :
    Flow.Runs machine (obtain gl p) h v t ↔ Resolved h gl p v ∧ t = h := by
  rw [← Flow.VM.execution_iff,← resolve_iff]
  exact (obtain_effect h gl p).trace

end JsProof.Test262.AccessorCatalogue.PathFlow

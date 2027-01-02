import JModelIteratorConsumerStart
import Test262IteratorClosure

/-!
A successful method or boolean-field read without a heap change is a data lookup if no getter can return that value unchanged. This condition is proved for each concrete client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
def Plain (call : Calls Cell) : Prop :=
  ∀ {fn i : ObjectId} {v : V} {h : Memory},
    call fn (.object i) [] h = (.normal v,h) → v = .undef

theorem static_iff {name : Key} (plain : Plain call) (present : v ≠ .undef) :
    staticRead h i name = some v ↔ IteratorApply.Read call h i name v := by
  rw [IteratorApply.read_iff]
  refine ⟨fun got => IteratorPlan.static_get got call,?_⟩
  rintro ⟨hit,search,read⟩
  rw [staticRead,search.run]
  cases hit with
  | none => cases read; exact False.elim (present rfl)
  | some found =>
    obtain ⟨holder,desc⟩ := found
    cases desc with
    | data => cases read; rfl
    | accessor getter setter e w =>
      cases getter with
      | none => cases read; exact False.elim (present rfl)
      | some fn =>
        have effect := Objects.get_iff.mp (show Get call h i name (.object i) h.nodes.length
          (.normal v,h) from ⟨_,search,read⟩)
        rw [Objects.get,search.run] at effect
        exact False.elim (present (plain (fn:=fn) (i:=i) (h:=h) (Option.some.inj effect)))

def FieldRead (call : Calls Cell) (h : Memory) (i : ObjectId) : Option Bool → Prop
  | none => True
  | some flag => IteratorApply.Read call h i closedKey (on flag)

theorem read_iff : FieldRead call h i b ↔ IteratorClosure.Inspected call h i b := by
  cases b with
  | none => rfl
  | some _ => exact IteratorApply.read_iff

theorem inspect_iff (plain : Plain call) :
    inspect h i b = true ↔ FieldRead call h i b := by
  refine ⟨fun ok => read_iff.mpr (IteratorClosure.inspected ok _),?_⟩
  cases b with
  | none => exact fun _ => rfl
  | some flag =>
    intro read
    have hit := (static_iff (v:=on flag) plain (by intro eq; cases eq)).mpr read
    rw [inspect,decide_eq_true_iff,IteratorClosure.readClosed,hit]
    rfl

end JsProof.JSCert.Registered.IteratorClassFields

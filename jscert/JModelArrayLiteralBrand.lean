import JModelArrayLiteralLayout
import Test262Literal
import FlowClassArrayExpression

/-! Reservation brands the fresh identity. Descendant allocations can
prepend new identities but preserve this fact, even after rebinding a local. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Objects.Arrays (Factory Contents Slots)
open Test262.LiteralScripts (Realm V Expression Base Statement factory)
open Test262.SearchScripts.SearchFlow (Code)
variable {h t : Realm} {i : ObjectId} {es : Contents} {ys : Slots}

theorem prior_brand (done : Arrays.Accumulates factory h es ys t)
    (prior : i ∈ h.extra.arrays) : i ∈ t.extra.arrays := by
  induction done with
  | empty => exact prior
  | hole _ ih | item _ ih => exact ih prior
  | nested _ _ _ first last =>
    apply last
    exact first (.tail _ prior)

theorem has_brand {ids : List ObjectId} (has : i ∈ ids) : ids.contains i = true := by
  change List.elem i ids = true
  induction has with
  | head =>
    rw [List.elem_cons,show (i == i) = true from Nat.beq_refl i]
  | tail a _ ih =>
    rw [List.elem_cons]
    cases i == a
    · exact ih
    · rfl

theorem branded (run : Runs machine (create factory es) h i t) :
    ArrayScripts.isArray t i = true := by
  obtain ⟨rfl,_,u,_,ran,_,rfl⟩ := created.mp run
  apply has_brand
  exact prior_brand (h:=factory.reserve h) (t:=u) ran (.head _)

theorem lookup_now (name : String) (v : V) :
    ArrayScripts.lookup (ArrayScripts.declare h name v) name = some v := by
  rw [ArrayScripts.lookup]
  change ((List.find? _ ((name,v)::h.extra.names)).map Prod.snd) = _
  rw [List.find?_cons_of_pos]
  · rfl
  · exact decide_eq_true (show name = name from rfl)

theorem declared_read {k : Nat} {obj : Object} {v : V} {w e c : Bool}
    (run : Runs machine (create factory es) h i t)
    (prior : h.node ArrayScripts.arrayProto = some obj)
    (index : k < Arrays.maxLength)
    (data : obj.own (Assign.indexKey k) = some (.data v w e c))
    (name : String) :
    let after := ArrayScripts.declare t name (.object i)
    ∃ u cells' o, Runs machine (cells factory es) (factory.reserve h) cells' u ∧
      after.node i = some o ∧ Arrays.lengthOf o = some (es.length,true) ∧
      o.own (Assign.indexKey k) = (Arrays.slot cells' k).map Descriptor.fresh ∧
      (Expression.path (.localRef name) [Assign.indexKey k]).eval after =
        some ((Arrays.slot cells' k).getD v,after) := by
  let after := ArrayScripts.declare t name (.object i)
  have brand : ArrayScripts.isArray after i = true := branded (h:=h) (t:=t) run
  obtain ⟨u,values,o,ran,node,length,own,read⟩ :=
    inherited run rfl prior index data (after:=after) rfl
  exact ⟨_,_,_,ran,node,length,own,(LiteralScripts.path_iff ..).mpr
    ⟨.object i,lookup_now name _,.next brand (read _) .stop⟩⟩

end JsProof.JSCert.Registered.ArrayLiteralVM

import JSourceGetterHolder

/-! Create a distinct receiver pointing at the new holder, using the
    saved heap from the first allocation and write. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


def Accessor.child : Object := { prototype := some 65537 }

def Accessor.instanceCell := record Accessor.child Accessor.label nilV

def Accessor.create := F.object_new_2 (F.value_object_1 (addressOf 65537)) F.lit12

theorem Accessor.created : Accessor.create.val = Accessor.instanceCell := by
  have name : F.lit12.val = Accessor.label := by rfl'
  have parentValue : (F.value_object_1 (addressOf 65537)).val = loc 65537 :=
    Binder.location_image rfl
  change op {} "object_new" [(F.value_object_1 (addressOf 65537)).val,F.lit12.val] = _
  rw [parentValue,name]
  exact compute_eq r350 (by simp [loc,Accessor.label,units,T.ok]) rfl

theorem Accessor.child_fresh (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    Fresh (Accessor.holder valid desc).val Accessor.instanceCell := by
  rw [Accessor.installed]
  have saved : IsObj (getObj (insertObject initial 1 (Accessor.recordAt word desc)) (loc 65537)) := by
    change IsObj (getObj _ (Heap.address 1))
    rw [(allocation_start.object_alloc _).2.2.1]
    exact (Accessor.fresh live word).live
  exact Fresh.ordinary (initial_state.insert_object allocation_start (Accessor.fresh live word))
    (v := loc 65537) (.inr ⟨_,rfl,saved⟩) [79,98,106,101,99,116]

theorem Accessor.child_alloc (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    (F.object_alloc_2 (Accessor.holder valid desc) Accessor.create).val =
      pair (Heap.address 2) (insertObject (Accessor.holder valid desc).val 2 Accessor.instanceCell) := by
  change op {} "object_alloc" [(Accessor.holder valid desc).val,Accessor.create.val] = _
  rw [Accessor.created]
  obtain ⟨ok,a⟩ := Accessor.prepared valid live
  have clean := (Accessor.child_fresh valid live).live.clean
  apply compute_eq r323 (both_ok ok.clean clean)
  obtain ⟨objects,env,shape⟩ := a.layout
  rw [shape]
  rfl

def Accessor.heap (valid : Text.Valid word) (live : LiveDescriptor initial desc) : E .t_state :=
  ⟨insertObject (Accessor.holder valid desc).val 2 Accessor.instanceCell,
    .second ((Accessor.child_alloc valid live) ▸
      (F.object_alloc_2 (Accessor.holder valid desc) Accessor.create).property)⟩

theorem Accessor.final (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    WithStmt.Prepared (Accessor.heap valid live).val 3 := by
  obtain ⟨ok,a⟩ := Accessor.prepared valid live
  exact ⟨ok.insert_object a (Accessor.child_fresh valid live), a.object_step _⟩

theorem Accessor.old (valid : Text.Valid word) (live : LiveDescriptor initial desc)
    {k : T} (ne : k ≠ Heap.address 2) :
    getObj (Accessor.heap valid live).val k = getObj (Accessor.holder valid desc).val k :=
  ((Accessor.prepared valid live).alloc.object_alloc _).2.2.2.1 k ne

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.created
#print axioms JsProof.JSCert.Source.Accessor.child_fresh
#print axioms JsProof.JSCert.Source.Accessor.child_alloc
#print axioms JsProof.JSCert.Source.Accessor.final
#print axioms JsProof.JSCert.Source.Accessor.old

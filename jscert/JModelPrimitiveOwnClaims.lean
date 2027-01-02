import JModelPrimitiveParentFile
import JModelAccessorEdgeProbe

/-! Values on the right of assertions are obtained by processing the
whole list in order. Named references still resolve to the same values
on a heap extended by the temporary collection. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveOwn
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}
open Test262.PrimitiveDescriptor (Expected Program)
open PrimitiveParent (expected Located located value shared slot exists_value)
open AccessorEdge (Probing probing)
variable {item : PrimitiveDescriptor.Program}

def claims (s : Site) : List Expected → Code Unit Unit
  | [] => .done ()
  | x::xs => (expected s x).bind fun _ => claims s xs

theorem claimed {xs : List Expected} :
    Trace (claims s xs) h () h ↔ BigIntMethod.Visits (PrimitiveParent.Matches s h) xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => trace_iff.mpr .done⟩
  | cons x xs ih =>
    rw [claims,bind_iff]
    constructor
    · rintro ⟨_,u,first,rest⟩
      obtain ⟨fact,rfl⟩ := PrimitiveParent.matching.mp first
      exact .cons fact (ih.mp rest)
    · intro each
      cases each with
      | cons first rest =>
        exact ⟨(),h,PrimitiveParent.matching.mpr ⟨first,rfl⟩,ih.mpr rest⟩

theorem initial {xs : List Expected} :
    BigIntMethod.Visits (Expected.Holds s) xs ↔
      Trace (claims s xs) s.path.heap () s.path.heap := by
  rw [claimed]
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => .nil⟩
  | cons x xs ih =>
    have agree : x.Holds s ↔ PrimitiveParent.Matches s s.path.heap x := by cases x <;> rfl
    constructor
    · intro seen
      cases seen with
      | cons x xs => exact .cons (agree.mp x) (ih.mp xs)
    · intro seen
      cases seen with
      | cons x xs => exact .cons (agree.mpr x) (ih.mpr xs)

theorem preserved {xs : List Expected} (ok : Trace (claims s xs) h () h) (o : Object) :
    Trace (claims s xs) (h.allocate o).2 () (h.allocate o).2 := by
  apply claimed.mpr
  have seen := claimed.mp ok
  clear ok
  induction seen with
  | nil => exact .nil
  | @cons x _ first rest ih =>
    apply BigIntMethod.Visits.cons _ ih
    cases x with
    | literal => exact first
    | reference => exact shared (exists_value s) first o

end JsProof.JSCert.Registered.PrimitiveOwn

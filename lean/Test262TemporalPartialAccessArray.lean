import Test262TemporalPartialAccessGather

/-!
Ordinary array reads for the for-of loop. Preserve the literal's own slots
across each pair of property definitions and each new exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {ids : List ObjectId} {n pos : Nat}

def values (ids : List ObjectId) : List V := ids.map Value.object

/-- The array's own data properties suffice even as the referenced objects change. -/
def Dense (w : World S) (a n pos : Nat) (ids : List ObjectId) :=
  pos + ids.length = n ∧ a ∉ ids ∧ ∃ o, w.heap.node a = some o ∧
    o.own lengthKey = some (.data (.primitive (.number (.ofNat n))) true false false) ∧
    ∀ j y, Arrays.slot ((values ids).map some) j = some y →
      o.own (indexKey (pos+j)) = some (.fresh y)

theorem store (r : Realm) (w : World S) (live : EligibleList r base w ids)
    (small : ids.length ≤ Arrays.maxLength) :
    ∃ a t, TemporalTypes.Literal r w (values ids) a t ∧
      Dense t a ids.length 0 ids ∧ w.extendsHeap t := by
  let o := Arrays.build (some r.arrayProto) ids.length ((values ids).map some)
  have size : (values ids).length = ids.length := List.length_map _
  have ok : Arrays.literal (some r.arrayProto) ((values ids).map some) = some o := by
    rw [Arrays.literal,List.length_map,size,ite_eq_left small]
  obtain ⟨fresh,node,_,pres⟩ := World.push_state w o none
  refine ⟨_,_,⟨o,ok,rfl,rfl⟩,⟨Nat.zero_add _,?_,o,node,rfl,?_⟩,pres⟩
  · intro mem
    obtain ⟨_,_,_,_,_,_,_,hit⟩ := live.2 _ mem
    rw [fresh] at hit
    cases hit
  · intro j y hit
    have lt := TemporalTypes.index hit
    rw [size] at lt
    rw [Nat.zero_add,Arrays.literal_slot ok j (Nat.lt_of_lt_of_le lt small),hit]
    rfl

theorem Dense.length (h : Dense w a n pos ids) :
    Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) := by
  obtain ⟨_,_,_,node,len,_⟩ := h
  exact IntrinsicOwn.reads node len

theorem Dense.head (h : Dense w a n pos (i::ids)) :
    Reads w.heap a (indexKey pos) (.object i) := by
  obtain ⟨_,_,_,node,_,field⟩ := h
  exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node (field 0 _ rfl)

theorem Dense.next (h : Dense w a n pos (i::ids)) (frame : Outside w i u)
    (ut : u.extendsHeap t) : Dense t a n (pos+1) ids := by
  obtain ⟨size,away,o,node,len,field⟩ := h
  have notHead : a ≠ i := by intro eq; apply away; rw [eq]; exact .head _
  have current := frame.node _ _ node notHead
  refine ⟨?_,fun hit => away (.tail _ hit),o,(ut.2 _ _ current).1,len,?_⟩
  · rw [Nat.add_right_comm]; exact size
  intro j y hit
  rw [Nat.add_right_comm,Nat.add_assoc]
  exact field (j+1) y hit

end JsProof.Test262.TemporalPartialAccess

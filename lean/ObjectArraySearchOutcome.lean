import ObjectArraySearchSparse

/-!
A compressed ordinary search has the same ordered first hit or
exhaustive miss as the uncompressed search. An answer at index
zero always returns +0, even with a fromIndex argument of −0.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch.Gap
open Values

variable {S : Type}

inductive Position (q : Query S) (start last : Heap S) : Option Nat → Prop where
  | hit : Prefix q start 0 prior stop → stop < q.window.count →
      k = q.window.index stop → k < q.window.length →
      q.atPosition prior stop = some (.normal (some v),last) →
      equal q.method v q.needle = true → Position q start last (some k)
  | absent : Prefix q start 0 last q.window.count → Position q start last none

def Accounted (ops : Ops S) (h : Heap S) (r : Request) (v : Value) (t : Heap S) :=
  ∃ q start k, prepare ops h r = some (.normal q,start) ∧
    q.method = r.method ∧ q.needle = r.needle ∧
    Position q start t k ∧ v = answer r.method k

variable {ops : Ops S} {h t : Heap S} {r : Request} {v : Value} {m : Method}
  {plan : Query S → Heap S → List Nat}

theorem accounted (yes : Replayed ops h r (.normal v,t)) : Accounted ops h r v t := by
  obtain ⟨tr,searched,out⟩ := yes
  cases searched with
  | typeError | thrown => cases out
  | @ready start q tr prep visits =>
    have chosen := ready_ops prep
    cases status : tr.result with
    | throwValue | typeError => rw [status] at out; cases out
    | normal atIndex =>
      rw [status] at out
      cases out
      refine ⟨q,start,atIndex,prep,chosen.2.1,chosen.2.2,?_,rfl⟩
      cases atIndex with
      | none => exact .absent (visits.miss status)
      | some k =>
        obtain ⟨_,_,_,earlier,live,offset,limit,slot,cmp⟩ := visits.first status
        exact .hit earlier live offset limit slot cmp

theorem run_first (plain : Plain ops)
    (yes : runWith plan ops h r = some (.normal v,t)) : Accounted ops h r v t :=
  accounted (run_sound plain yes)

theorem zero_answer (ordinary : m ≠ .includes) :
    answer m (some 0) = .primitive (.number .posZero) := by
  cases m with
  | includes => exact False.elim (ordinary rfl)
  | _ => rfl

end JsProof.Objects.ArraySearch.Gap

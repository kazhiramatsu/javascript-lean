import Test262ThrowValueLaws
import ObjectRules

/-!
A throw carries the original object identity. A handler may mutate that object, and a successful write to an existing own writable data property is visible through every other reference to the same identity. Frame conditions cover all other fields and nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
open JsProof.Objects (ObjectId Key Heap Calls Object)
open GeneratorMeta (unpack repack)

variable {S : Type}

def catcher (i : ObjectId) (k : Handler (Heap S) Objects.Value) (h : Heap S) :=
  run .undef (raise (.object i)) (some k) none h

theorem catcher_iff {i : ObjectId} {k : Handler (Heap S) Objects.Value} {h out} :
    catcher i k h = some out ↔
    ∃ r, k (.object i) h = some r ∧ restore .undef r = out := by
  unfold catcher
  rw [run_iff]
  exact caught_iff (t := h) (x := Objects.Value.object i) rfl

theorem empty_ref (i : ObjectId) (h : Heap S) :
    catcher i (fun _ => empty) h = some (.normal (some .undef),h) :=
  catcher_iff.mpr ⟨_,rfl,rfl⟩

def replace (call : Calls S) (key : Key) (v : Objects.Value) :
    Handler (Heap S) Objects.Value
  | .object i,h => do
    let (.normal true,w) ← Objects.set call h i key v (.object i) 1 | none
    pure (.normal (some v),w)
  | _,_ => none

theorem replace_iff {call : Calls S} {h : Heap S} {i key v w} :
    catcher i (replace call key v) h = some (.normal (some v),w) ↔
    Objects.Set call h i key v (.object i) 1 (.normal true,w) := by
  rw [catcher_iff,Objects.set_iff]
  constructor
  · rintro ⟨r,ran,eq⟩
    rw [replace] at ran
    obtain ⟨⟨status,t⟩,hit,ok⟩ := unpack ran
    cases status with
    | normal yes =>
      cases yes with
      | true => cases ok;cases eq;exact hit
      | false => cases ok
    | _ => cases ok
  · intro ok
    refine ⟨(.normal (some v),w),?_,rfl⟩
    rw [replace]
    exact repack ok rfl

variable {call : Calls S} {h : Heap S} {i : ObjectId} {o : Object} {key : Key}
  {old v : Objects.Value} {e c : Bool}

theorem replaced (node : h.node i = some o) (own : o.own key = some (.data old true e c))
    (call : Calls S) (v : Objects.Value) :
    catcher i (replace call key v) h =
      some (.normal (some v),h.setNode i (o.put key (.data v true e c))) :=
  replace_iff.mpr ⟨_,.own node own,.data (.replace node own)⟩

theorem data_read {v : Objects.Value} {w : Bool} (node : h.node i = some o)
    (own : o.own key = some (.data v w e c)) (call : Calls S) :
    Objects.Get call h i key (.object i) 1 (.normal v,h) :=
  ⟨_,.own node own,.data⟩

theorem alias_read {t : Heap S} (node : h.node i = some o)
    (own : o.own key = some (.data old true e c))
    (hit : catcher i (replace call key v) h = some (.normal (some v),t)) :
    Objects.Get call t i key (.object i) 1 (.normal v,t) ∧
    (∀ j, j ≠ i → t.node j = h.node j) ∧
    (∀ k, k ≠ key → ∃ next, t.node i = some next ∧ next.own k = o.own k) := by
  rw [replaced node own] at hit
  cases hit
  have found := Objects.Heap.node_setNode node (o.put key (.data v true e c))
  exact ⟨data_read found (Objects.Object.own_put _ _ _) call,
    fun _ ne => Objects.Heap.node_setNode_other _ ne _,
    fun _ ne => ⟨_,found,Objects.Object.own_put_other _ ne _⟩⟩

end JsProof.Test262.TryFlow

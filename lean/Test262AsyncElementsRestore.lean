import Test262AsyncElementsSyntax

/-!
The pinned propertyHelper.js implementation finishes the destructive
configurability test before re-defining the original own property when
restore is true. This changes the key order. Preserve all other descriptors
and the function identity instead of assuming equality of the entire heap.
Only an ordinary, extensible holder with the complete method descriptor
is admitted. No Proxy or exotic [[DefineOwnProperty]] is involved.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Objects Classes Classes.WithProperties

def unlikely : Objects.Value := .primitive (.text ((bytes "unlikelyValue").map Char.toNat))

def methodSlot (id : ObjectId) : Descriptor := .data (.object id) true false true

def removed (o : Object) (k : Key) (id : ObjectId) : Object :=
  ((o.put k (.data unlikely true false true)).put k (methodSlot id)).erase k

def redefined (h : Store) (i : ObjectId) (o : Object) (name : Text) (id : ObjectId) : Store :=
  let k := Key.string name
  let deleted := trip h i o k (.object id) unlikely false
  deleted.setNode i ((removed o k id).put k (methodSlot id))

def Restored (h : Store) (i : ObjectId) (o : Object) (name : Text) (id : ObjectId)
    (final : Store) : Prop :=
  let k := Key.string name
  ∃ deleted before after,
    h.node i = some o ∧ o.own k = some (methodSlot id) ∧
    trial (.object id) = some unlikely ∧
    (∀ call, Probe call h i k (.object id) unlikely false deleted) ∧
    deleted.node i = some before ∧ before.own k = none ∧ before.extensible = true ∧
    final = deleted.setNode i (before.put k (methodSlot id)) ∧
    final.node i = some after ∧ after.own k = some (methodSlot id) ∧
    (∀ call, Get call final i k (.object i) 1 (.normal (.object id),final)) ∧
    final.extra = h.extra ∧ after.prototype = o.prototype ∧ after.extensible = o.extensible ∧
    (∀ q, q ≠ k → after.own q = o.own q) ∧ (∀ j, j ≠ i → final.node j = h.node j)

theorem redefined_restores {h : Store} {i : ObjectId} {o : Object} {name : Text} {id : ObjectId}
    (node : h.node i = some o) (own : o.own (.string name) = some (methodSlot id))
    (ext : o.extensible = true) :
    Restored h i o name id (redefined h i o name id) := by
  let k := Key.string name
  let c := o.put k (.data unlikely true false true)
  let r := c.put k (methodSlot id)
  let before := removed o k id
  let after := before.put k (methodSlot id)
  let deleted := trip h i o k (.object id) unlikely false
  let final := redefined h i o name id
  have d : deleted.node i = some before :=
    Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node c) r) before
  have back : final.node i = some after := Heap.node_setNode d _
  have again : after.own k = some (methodSlot id) := before.own_put _ _
  refine ⟨deleted,before,after,node,own,?_,fun call => trip_probe call node own unlikely,
    d,r.own_erase _,ext,rfl,back,again,?_,rfl,rfl,rfl,?_,?_⟩
  · change (if Objects.Value.object id = unlikely then _ else some unlikely) = some unlikely
    exact ite_eq_right (by intro eq; cases eq)
  · exact fun _ => ⟨_,.own back again,.data⟩
  · intro q ne
    unfold after before removed
    rw [Object.own_put_other _ ne, Object.own_erase_other _ ne,
      Object.own_put_other _ ne, Object.own_put_other _ ne]
  · intro j ne
    unfold redefined trip
    dsimp only
    rw [Heap.node_setNode_other _ ne, Heap.node_setNode_other _ ne,
      Heap.node_setNode_other _ ne, Heap.node_setNode_other _ ne]

theorem bindSome {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem guardSome {A : Type} {b : Bool} {m : Option A} {v : A}
    (ok : (guard b >>= fun _ => m) = some v) : b = true ∧ m = some v := by
  cases b with
  | false => cases ok
  | true => exact ⟨rfl,ok⟩

def functionAt : Option Descriptor → Option ObjectId
  | some (.data (.object id) true false true) => some id
  | _ => none

theorem functionAt_slot {d : Option Descriptor} {id : ObjectId}
    (ok : functionAt d = some id) : d = some (methodSlot id) := by
  unfold functionAt at ok
  split at ok
  · cases ok; rfl
  · cases ok

def Entry.restore (e : Entry) (h : Store) : Option Store := do
  let i ← e.target.id h
  let o ← h.node i
  let id ← functionAt (o.own (.string key))
  guard o.extensible
  let final := redefined h i o key id
  let observed ← Reference.read ⟨e.receiver,"m"⟩ final
  guard (Properties.same observed (.object id))
  return final

def Entry.Recovered (e : Entry) (h final : Store) : Prop :=
  ∃ i o id, e.target.id h = some i ∧ Restored h i o key id final ∧
    Reference.Reads ⟨e.receiver,"m"⟩ final (.object id)

theorem Entry.recovered {e : Entry} {h final : Store} (ok : e.restore h = some final) :
    e.Recovered h final := by
  unfold restore at ok
  obtain ⟨i,found,ok⟩ := bindSome ok
  obtain ⟨o,node,ok⟩ := bindSome ok
  obtain ⟨id,slot,ok⟩ := bindSome ok
  obtain ⟨ext,ok⟩ := guardSome ok
  obtain ⟨seen,observed,ok⟩ := bindSome ok
  obtain ⟨eq,done⟩ := guardSome ok
  have same := (Properties.same_iff _ _).mp eq
  have result : redefined h i o key id = final := Option.some.inj done
  subst final
  subst seen
  exact ⟨i,o,id,found,redefined_restores node (functionAt_slot slot) ext,
    Reference.reads observed⟩

end JsProof.Test262.AsyncElements

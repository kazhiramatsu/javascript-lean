import Test262ModuleJSONData

/-! Track actual array and record construction, including overwrites
of duplicate record keys. Only a value originating from an array
production can have the array-prototype link in this closed image. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONHeap
open Objects
open ModuleJSON.Data (Shape insert initial)
open GeneratorMeta (V Store key)

inductive Built (kind : Shape) : Nat → Object → Prop where
  | empty : Built kind 0 kind.base
  | next (prev : Built kind n o) (label : ModuleJSON.Data.label kind n input = some (k,tail)) :
      Built kind (n+1) (insert kind n o k v)

theorem Built.parent {kind n o} (ok : Built kind n o) :
    o.prototype = kind.base.prototype := by
  induction ok with
  | empty => rfl
  | next _ _ ih => cases kind <;> exact ih

theorem duplicate (i j : Nat) (o : Object) (k : Key) (v w : V) :
    let newer := insert .record j (insert .record i o k v) k w
    newer.own k = some (.fresh w) ∧ newer.prototype = o.prototype :=
  ⟨ModuleJSON.Data.own _ _ _ _,rfl⟩

theorem proto_insert (i : Nat) (o : Object) (v : V) :
    let newer := insert .record i o (key "__proto__") v
    newer.prototype = o.prototype ∧ newer.own (key "__proto__") = some (.fresh v) :=
  ModuleJSON.Data.proto_is_data _ _ _

inductive Created : Store → Prop where
  | seed : Created initial
  | append (previous : Created h) (built : Built kind n o) : Created (h.allocate o).2

theorem appended (h : Store) (v o : Object) (i : ObjectId)
    (hit : (h.allocate v).2.node i = some o) :
    h.node i = some o ∨ (i = h.nodes.length ∧ o = v) := by
  obtain ⟨nodes,u⟩ := h
  induction nodes generalizing i with
  | nil =>
    cases i with
    | zero => exact .inr ⟨rfl,(Option.some.inj hit).symm⟩
    | succ i =>
      cases i <;> cases hit
  | cons obj tail ih =>
    cases i with
    | zero => exact .inl hit
    | succ i =>
      rcases ih i hit with old|⟨eq,same⟩
      · exact .inl old
      · exact .inr ⟨congrArg Nat.succ eq,same⟩

def ArrayBirth (i : ObjectId) (o : Object) :=
  ∃ h n, Created h ∧ h.nodes.length = i ∧ Built .array n o

theorem Created.array {h i o} (memory : Created h) (hit : h.node i = some o)
    (link : o.prototype = some 1) : ArrayBirth i o := by
  induction memory with
  | seed =>
    cases i with
    | zero => cases hit; cases link
    | succ i =>
      cases i with
      | zero => cases hit; cases link
      | succ i => cases i <;> cases hit
  | @append before kind n v valid built ih =>
    rcases appended before v o i hit with old|⟨eq,rfl⟩
    · exact ih old
    · rw [built.parent] at link
      cases kind with
      | record => cases link
      | array => exact ⟨before,n,valid,eq.symm,built⟩

theorem array_iff {h i o} (memory : Created h) (hit : h.node i = some o) :
    o.prototype = some 1 ↔ ArrayBirth i o := by
  refine ⟨memory.array hit,?_⟩
  rintro ⟨_,_,_,_,built⟩
  exact built.parent

end JsProof.Test262.JSONHeap

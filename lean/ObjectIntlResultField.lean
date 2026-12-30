import ObjectIntlOptions

/-!
Fresh ordinary resolvedOptions results, projected onto one observable
field. The theorem holds for every parent missing that name and every
such receiver with the projected descriptor. It covers both the in test
and its subsequent Get, including an omitted option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultField
open Options (field)

def slot (key : String) (v : Option Value) : Object :=
  match v with
  | some x => ({prototype:=some 0} : Object).put (field key) (.fresh x)
  | none => {prototype:=some 0}

def hit (i : ObjectId) (v : Option Value) := v.map (fun x => (⟨i,.fresh x⟩ : Found))

theorem own (k v) : (slot k v).own (field k) = v.map Descriptor.fresh := by
  cases v with
  | none => rfl
  | some x => exact Object.own_put ..

structure Visible {S : Type} (h : Heap S) (i : ObjectId) (k : String) (v : Option Value) : Prop where
  search : Search h i (field k) 2 (hit i v)
  present : (hit i v).isSome = v.isSome
  read : ∀ call, Get call h i (field k) (.object i) 2 (.normal (v.getD .undef),h)

theorem visible {S : Type} {h : Heap S} {i : ObjectId} {o base : Object}
    {k : String} {v : Option Value} (node : h.node i = some o) (proto : o.prototype = some 0)
    (value : o.own (field k) = v.map Descriptor.fresh) (parent : h.node 0 = some base)
    (missing : base.own (field k) = none) (last : base.prototype = none) : Visible h i k v := by
  cases v with
  | none =>
    have no : Search h i (field k) 2 none := .parent node value proto (.missing parent missing last)
    exact ⟨no,rfl,fun _ => ⟨_,no,.absent⟩⟩
  | some x =>
    have present : Search h i (field k) 2 (some ⟨i,.fresh x⟩) := .own node value
    exact ⟨present,rfl,fun _ => ⟨_,present,.data⟩⟩

structure Fresh (k : String) (v : Option Value) : Prop where
  allocated : ∀ (h : Heap Unit), h.node 0 = some {} →
    let i := h.nodes.length
    let t := (h.allocate (slot k v)).2
    h.node i = none ∧ t.node i = some (slot k v) ∧
      (slot k v).own (field k) = v.map Descriptor.fresh ∧ Visible t i k v

theorem fresh (k : String) (v : Option Value) : Fresh k v := by
  refine ⟨fun h parent => ⟨Heap.allocate_fresh h (slot k v),Heap.node_allocate h (slot k v),own ..,?_⟩⟩
  have proto : (slot k v).prototype = some 0 := by cases v <;> rfl
  exact visible (Heap.node_allocate h _) proto (own ..) (Heap.allocate_preserves parent _) rfl rfl

end JsProof.Objects.Intl.ResultField

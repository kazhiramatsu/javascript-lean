import Test262ObjectLiteral

/-!
Consequences independent of a particular Script. Every declared var
has an own global slot even across repeated declarations. Ordinary
property definitions leave other keys and the prototype untouched,
while direct prototype setters preserve all existing descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

def declares (x : String) : List Statement → Prop
  | [] => False
  | .declare y _ :: rest => x = y ∨ declares x rest
  | _ :: rest => declares x rest

theorem reserves {x steps} (found : declares x steps) :
    (reserved steps).own (key x) = some (.data .undef true true false) := by
  induction steps with
  | nil => cases found
  | cons s ss ih =>
    cases s with
    | declare y rhs =>
      rw [reserved]
      by_cases same : key x = key y
      · rw [same,Object.own_put]
      · rw [Object.own_put_other _ same]
        rcases found with equal | prior
        · cases equal; exact False.elim (same rfl)
        · exact ih prior
    | _ => exact ih found

theorem initialized {x steps} (found : declares x steps) :
    lookup (initial steps) x = some .undef := by
  change (match (reserved steps).own (key x) with
    | some (.data v true true false) => some v
    | _ => none) = _
  rw [reserves found]

theorem global_script {x steps} (found : declares x steps) (v : V) :
    let h := initial steps
    ∃ t, bind h x v = some t ∧ lookup t x = some v ∧
      (∀ i, i ≠ global → t.node i = h.node i) ∧
      (∀ y, key y ≠ key x → lookup t y = lookup h y) := by
  let h := initial steps
  let o := reserved steps
  let n := o.put (key x) (.data v true true false)
  have node : h.node global = some o := rfl
  have hit : bind h x v = some (h.setNode global n) := by
    rw [bind,node]
    change (match (reserved steps).own (key x) with
      | some (.data _ true true false) => some (h.setNode global n)
      | _ => none) = _
    rw [reserves found]
  obtain ⟨_,_,_,_,_,read,frame⟩ := written hit
  refine ⟨_,hit,read,frame,?_⟩
  intro y separate
  rw [lookup,lookup,Heap.node_setNode node n,node]
  change (match (o.put (key x) (.data v true true false)).own (key y) with
    | some (.data w true true false) => some w
    | _ => none) = _
  rw [Object.own_put_other _ separate]
  rfl

theorem computed_proto_is_data {h i v t}
    (ok : Entry.run h i (.data true protoKey (.ref (.value v))) = some t) :
    Defined h i protoKey (.data (.primitive v)) t :=
  put_sound ok

theorem proto_is_not_data {h i v t}
    (ok : Entry.run h i (.data false protoKey (.ref (.value v))) = some t) :
    Prototype h i (.primitive v) t :=
  prototype_sound ok

theorem shorthand_is_data {h i t} (ok : Entry.run h i (.shorthand "__proto__") = some t) :
    ∃ v, lookup h "__proto__" = some v ∧ Defined h i protoKey (.data v) t := by
  cases Entry.run_sound ok with
  | shorthand read step => exact ⟨_,read,step⟩

theorem prototype_frame {h i v t o} (step : Prototype h i v t) (node : h.node i = some o) :
    ∃ n, t.node i = some n ∧ n.properties = o.properties := by
  cases step with
  | object changed | null changed =>
    obtain ⟨_,_,_,n,prior,after,_,same,_⟩ := changed.final
    cases Option.some.inj (node.symm.trans prior)
    exact ⟨n,after,same⟩
  | _ => exact ⟨o,node,rfl⟩

theorem overwrite {h i k d t o} (step : Defined h i k d t) (node : h.node i = some o) :
    ∃ n, t.node i = some n ∧ n.own (.string k) = some (d.effect (o.own (.string k))) ∧
      n.prototype = o.prototype ∧
      n.creationOrder = if (o.own (.string k)).isSome then o.creationOrder
        else o.creationOrder ++ [.string k] := by
  obtain ⟨_,_,_,n,prior,after,own,proto,_,order⟩ := step.final
  cases Option.some.inj (node.symm.trans prior)
  exact ⟨n,after,own,proto,order⟩

theorem repeated_get {h i k g t o prev s e c} (step : Defined h i k (.getter g) t)
    (node : h.node i = some o) (old : o.own (.string k) = some (.accessor prev s e c)) :
    ∃ n, t.node i = some n ∧ n.own (.string k) = some (.accessor (some g) s true true) ∧
      n.creationOrder = o.creationOrder := by
  obtain ⟨n,after,own,_,order⟩ := overwrite step node
  rw [old] at own order
  exact ⟨n,after,own,order⟩

theorem repeated_set {h i k s t o g prev e c} (step : Defined h i k (.setter s) t)
    (node : h.node i = some o) (old : o.own (.string k) = some (.accessor g prev e c)) :
    ∃ n, t.node i = some n ∧ n.own (.string k) = some (.accessor g (some s) true true) ∧
      n.creationOrder = o.creationOrder := by
  obtain ⟨n,after,own,_,order⟩ := overwrite step node
  rw [old] at own order
  exact ⟨n,after,own,order⟩

theorem replace_by_data {h i k v t o old} (step : Defined h i k (.data v) t)
    (node : h.node i = some o) (prior : o.own (.string k) = some old) :
    ∃ n, t.node i = some n ∧ n.own (.string k) = some (.fresh v) ∧
      n.creationOrder = o.creationOrder := by
  obtain ⟨n,after,own,_,order⟩ := overwrite step node
  rw [prior] at own order
  exact ⟨n,after,own,order⟩

theorem signed_zero :
    let pos := Objects.Value.primitive (.number (.ofNat 0))
    let neg := Objects.Value.primitive (.number (Number.ofNat 0).negate)
    Test262.Properties.same pos neg = false ∧ DescriptorScripts.strictEq pos neg = true := by
  exact ⟨rfl,rfl⟩
end JsProof.Test262.ObjectLiteral

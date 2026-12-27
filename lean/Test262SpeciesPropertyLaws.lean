import Test262SpeciesProperty

/-! ECMA-262 (2025) §§7.3.6, 10.1.6.3 and 10.4.2.1. Indexed output
definition can replace a configurable, non-writable element which would
reject direct assignment. Deleting an array index does not shorten it. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProperties
open Objects

variable {h : Realm} {i : ObjectId} {o : Object} {original value : V} {en : Bool}

def Within (h : Realm) (i : ObjectId) (o : Object) : Prop :=
  h.extra.arrays.contains i = true → ∃ n w, Arrays.lengthOf o = some (n,w) ∧ 0 < n

theorem read_only (node : h.node i = some o)
    (old : o.own (Assign.indexKey 0) = some (.data original false en true)) (v : V) :
    Objects.Set SpeciesScripts.calls h i (Assign.indexKey 0) v (.object i) 1 (.normal false,h) :=
  ⟨_,.own node old,.readonly⟩

theorem not_extension {n : Nat} (inside : 0 < n) :
    Arrays.eligible n (Assign.indexKey 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro high
  obtain ⟨idx,parsed,le⟩ := Arrays.eligible_iff.mp high
  have key : (Assign.indexKey 0).arrayIndex = some 0 := rfl
  cases Option.some.inj (key.symm.trans parsed)
  exact (Nat.not_le_of_lt inside) le

theorem replace (node : h.node i = some o) (inside : Within h i o)
    (old : o.own (Assign.indexKey 0) = some (.data original false en true)) (v : V) :
    SpeciesScripts.define h i 0 v =
      some (.normal (),h.setNode i (o.put (Assign.indexKey 0) (.fresh v))) := by
  have can : SpeciesScripts.writable o (Assign.indexKey 0) = true := by
    rw [SpeciesScripts.writable,old]
    rfl
  rw [SpeciesScripts.define,node]
  dsimp only [Bind.bind,Option.bind]
  rw [can]
  cases brand : h.extra.arrays.contains i with
  | false => rfl
  | true =>
    obtain ⟨n,w,length,positive⟩ := inside brand
    rw [length]
    dsimp only
    rw [Arrays.defineSlot,not_extension positive]
    rfl

theorem replacement (node : h.node i = some o) (inside : Within h i o)
    (old : o.own (Assign.indexKey 0) = some (.data original false en true)) (v : V) :
    ∃ t updated, SpeciesScripts.define h i 0 v = some (.normal (),t) ∧
      t.node i = some updated ∧ updated.own (Assign.indexKey 0) = some (.data v true true true) ∧
      updated.own Assign.lengthKey = o.own Assign.lengthKey ∧ t.extra = h.extra := by
  refine ⟨_,_,replace node inside old v,Heap.node_setNode node _,Object.own_put _ _ _,?_,rfl⟩
  exact Object.own_put_other o (Ne.symm (Arrays.indexKey_not_length (i := 0) (by decide))) _

variable {s t : Store} {obj desc : Object} {w b : Bool}

theorem delete_probe (node : s.node i = some obj)
    (old : obj.own (Assign.indexKey 0) = some (.data value w b true)) :
    ∃ t u, DescriptorScripts.configurable s i (Assign.indexKey 0) = some (true,t) ∧
      t.node i = some u ∧ u.own (Assign.indexKey 0) = none ∧
      u.own Assign.lengthKey = obj.own Assign.lengthKey := by
  obtain ⟨deleted,newNode,absent⟩ := Properties.delete_present node old rfl
  refine ⟨_,_,?_,newNode,absent,?_⟩
  · rw [DescriptorScripts.configurable,deleted]
    dsimp only [Bind.bind,Option.bind]
    rw [newNode]
    dsimp only
    rw [absent]
    rfl
  · exact Object.own_erase_other obj (Ne.symm (Arrays.indexKey_not_length (i := 0) (by decide)))

theorem enumerates (node : s.node i = some obj)
    (old : obj.own (Assign.indexKey 0) = some (.data value w true b)) :
    Properties.Enumerates s i (Assign.indexKey 0) :=
  .own node old rfl

theorem checked_value {d : Descriptor} {k : Key}
    (present : DescriptorScripts.requested desc .value = some value)
    (ok : DescriptorScripts.valueAt s i k d desc = some t) :
    Objects.Get DescriptorScripts.invoke s i k (.object i) s.nodes.length (.normal value,t) := by
  unfold DescriptorScripts.valueAt at ok
  rw [present] at ok
  obtain ⟨_,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨result,u⟩,read,seen⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | normal x =>
    obtain ⟨matchValue,eq⟩ := DescriptorScripts.guard_then.mp seen
    cases eq
    cases (Properties.same_iff _ _).mp matchValue
    exact Objects.get_iff.mpr read
  | _ => cases seen

theorem checks_in_order {k : Key} {d : Descriptor}
    (ok : DescriptorScripts.verifyPresent s i k d desc false = some t) :
    ∃ a b c, DescriptorScripts.valueAt s i k d desc = some a ∧
      DescriptorScripts.checkEnumerable a i k d desc = some b ∧
      DescriptorScripts.checkWritable b i k d desc = some c ∧
      DescriptorScripts.checkConfigurable c i k d desc = some t := by
  obtain ⟨_,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,third,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,last,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,_,first,second,third,last⟩

end JsProof.Test262.SpeciesProperties

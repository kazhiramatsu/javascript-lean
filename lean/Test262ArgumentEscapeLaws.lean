import Test262ArgumentEscape

/-! Observable consequences of a successful run. Creating the receiver
and returning the lexical arguments object use distinct identities. The
deleted key is absent on that same object after the last comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

variable {strict : Bool} {p : Construction} {h t : Store} {ns : List Nat} {s : Text}
  {i : ObjectId}

theorem Built.fresh (ok : Built strict h s ns (.normal (.object i),t)) :
    i = h.nodes.length + 1 ∧ h.nodes.length < i ∧
    t.node i = some (ArgumentProbes.localObject strict (values ns)) := by
  obtain ⟨res,slot⟩ := ok.escaped
  have id : i = h.nodes.length + 1 := Value.object.inj (Completion.normal.inj res)
  rw [id]
  exact ⟨rfl,Nat.lt_succ_self _,slot⟩

theorem Built.original (ok : Built strict h s ns (.normal (.object i),t))
    (small : (values ns).length ≤ Arrays.maxLength) {j : Nat} (idx : j < Arrays.maxLength) :
    ∃ o, t.node i = some o ∧ o.own ArgumentScripts.callerKey = none ∧
      o.own (Assign.indexKey j) = (Arguments.atIndex (values ns) j).map Descriptor.fresh :=
  ⟨_,ok.fresh.2.2,ArgumentScripts.no_caller strict _ _ _ small,slot small idx⟩

theorem Removed.absent (ok : Removed strict p h t) :
    ∃ o, t.node (h.nodes.length+1) = some o ∧ o.own (Assign.indexKey p.deleted) = none := by
  obtain ⟨i,u,_,built,deleted,_,_⟩ := ok
  obtain ⟨id,_,node⟩ := built.fresh
  rw [← id]
  let key := Assign.indexKey p.deleted
  let a := ArgumentProbes.localObject strict (values p.keptArgs)
  cases own : a.own key with
  | none =>
    have missing : Test262.Properties.delete u i key = some (.normal true,u) := by
      change u.node i = some a at node
      simp only [Test262.Properties.delete,node,own]
    have same := (Prod.mk.inj (Option.some.inj (deleted.symm.trans missing))).2
    rw [same]
    exact ⟨a,node,own⟩
  | some d =>
    have config : d.configurable = true := by
      cases flag : d.configurable with
      | true => rfl
      | false =>
        have refused : Test262.Properties.delete u i key = some (.normal false,u) := by
          unfold Test262.Properties.delete
          change u.node i = some a at node
          simp only [node,own,flag,Bool.false_eq_true,ite_false]
        cases Option.some.inj (deleted.symm.trans refused)
    obtain ⟨done,kept,gone⟩ := Test262.Properties.delete_present node own config
    have same := (Prod.mk.inj (Option.some.inj (deleted.symm.trans done))).2
    rw [same]
    exact ⟨_,kept,gone⟩

theorem loop_stops (p : Loop) (ok : Completes strict (.loop p)) :
    p.start+(p.stop-p.start) = p.stop ∧
    ∀ k, k < p.stop-p.start →
      p.start+k < p.stop ∧ ReadAt strict (values p.actuals) (p.start+k) :=
  ⟨ok.2.2.2.exits (Nat.le_of_lt ok.1),ok.2.2.2.every⟩

theorem constructor_post (ok : Completes strict (.construct p)) :
    ∃ a b t o, Saw strict initial p.marker p.sizeArgs Assign.lengthKey p.expectedSize a ∧
      Saw strict a p.marker p.readArgs (Assign.indexKey p.index) p.wanted b ∧
      Removed strict p b t ∧ t.node (b.nodes.length+1) = some o ∧
      o.own (Assign.indexKey p.deleted) = none := by
  obtain ⟨t,a,b,one,two,three⟩ := ok
  obtain ⟨o,node,gone⟩ := three.absent
  exact ⟨a,b,t,o,one,two,three,node,gone⟩

end JsProof.Test262.ArgumentEscape

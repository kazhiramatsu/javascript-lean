import ObjectCreateFrame

/-!
An extensible receiver with none of the requested keys accepts a
collected list of unique valid descriptors. This excludes a descriptor
failure in the write pass of Object.create for a private fresh target.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Creation
open Properties Lineage

variable {S : Type} {h t : Heap S} {i : ObjectId} {entries : Entries} {o : Object}

structure AppliedAll (before after : Object) (entries : Entries) : Prop where
  prototype : after.prototype = before.prototype
  extensible : after.extensible = true
  order : after.creationOrder = before.creationOrder ++ entries.map Prod.fst
  defined : ∀ pair ∈ entries, after.own pair.1 = some pair.2.complete
  kept : ∀ k, k ∉ entries.map Prod.fst → after.own k = before.own k

theorem apply_all (node : h.node i = some o) (ext : o.extensible = true)
    (unique : (entries.map Prod.fst).Nodup)
    (valid : ∀ pair ∈ entries, pair.2.valid = true)
    (missing : ∀ k ∈ entries.map Prod.fst, o.own k = none) :
    ∃ t final, Writes i h entries (.normal (.object i),t) ∧
      t.node i = some final ∧ AppliedAll o final entries := by
  induction entries generalizing h o with
  | nil =>
    exact ⟨h,o,.finish,node,rfl,ext,(List.append_nil _).symm,
      (fun _ bad => by cases bad),fun _ _ => rfl⟩
  | cons pair rest ih =>
    obtain ⟨k,d⟩ := pair
    rw [List.map_cons,List.nodup_cons] at unique
    obtain ⟨absent,tail⟩ := unique
    have free : o.own k = none := missing k (.head _)
    let updated := o.put k d.complete
    have install : Applied o k d updated := define_iff.mp
      ((create_iff free).mpr ⟨valid _ (.head _),ext,rfl⟩)
    have other : ∀ q ∈ rest.map Prod.fst, updated.own q = none := by
      intro q seen
      have ne : q ≠ k := by intro eq; subst q; exact absent seen
      exact (o.own_put_other ne d.complete).trans (missing q (.tail _ seen))
    obtain ⟨t,final,writes,found,all⟩ :=
      ih (Heap.node_setNode node updated) ext tail (fun _ p => valid _ (.tail _ p)) other
    refine ⟨t,final,.step node install writes,found,all.prototype,all.extensible,?_,?_,?_⟩
    · have first : updated.creationOrder = o.creationOrder ++ [k] := by
        rw [install.ordered,free]
        rfl
      rw [all.order,first,List.append_assoc,List.map_cons]
      rfl
    · intro pair present
      rcases List.mem_cons.mp present with rfl | later
      · exact (all.kept k absent).trans (o.own_put k _)
      · exact all.defined _ later
    · intro q missing
      have ne : q ≠ k := by intro eq; subst q; exact missing (.head _)
      exact (all.kept q (fun seen => missing (.tail _ seen))).trans (o.own_put_other ne _)

theorem writes_private {out : Outcome S Value} (node : h.node i = some o)
    (ext : o.extensible = true) (unique : (entries.map Prod.fst).Nodup)
    (valid : ∀ pair ∈ entries, pair.2.valid = true)
    (missing : ∀ k ∈ entries.map Prod.fst, o.own k = none)
    (ran : Writes i h entries out) :
    out.1 = .normal (.object i) ∧
      ∃ after, out.2.node i = some after ∧ AppliedAll o after entries := by
  obtain ⟨_,after,model,hit,applied⟩ := apply_all node ext unique valid missing
  cases Option.some.inj (ran.run.symm.trans model.run)
  exact ⟨rfl,after,hit,applied⟩

end JsProof.Objects.Creation

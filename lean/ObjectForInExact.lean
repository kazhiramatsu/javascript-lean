import ObjectForInVisible

/-!
On an unchanged heap every name returned is visible to ordinary
search and every visible name is returned. This is independent of
whether any accessor on that search path would throw when read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)

variable {S : Type} {h t : Heap S} {c next : Cursor} {k q : Text} {ks : List Text}

def Outstanding (h : Heap S) (c : Cursor) (q : Text) :=
  q ∉ c.seen ∧ Visible h c.base q

theorem Step.skip_outstanding (s : Step h c (.skip next)) (full : Complete h c) :
    Outstanding h c q ↔ Outstanding h next q := by
  cases s with
  | parent id node empty =>
    constructor
    · rintro ⟨unseen,yes⟩
      rw [id] at yes
      exact ⟨unseen,(parent_visible node (full.absent id node empty unseen)).mp yes⟩
    · rintro ⟨unseen,yes⟩
      refine ⟨unseen,?_⟩
      rw [id]
      exact (parent_visible node (full.absent id node empty unseen)).mpr yes
  | visited | removed => exact Iff.rfl
  | hidden id node _ _ own hidden =>
    constructor
    · rintro ⟨unseen,yes⟩
      refine ⟨fun mem => ?_,yes⟩
      have mem := List.mem_cons.mp mem
      have eq := mem.resolve_right unseen
      rw [id,eq] at yes
      have conflict := (own_visible node own).mp yes
      rw [hidden] at conflict
      cases conflict
    · rintro ⟨unseen,yes⟩
      exact ⟨fun known => unseen (.tail _ known),yes⟩

theorem Step.emit_outstanding (s : Step h c (.emit k next)) :
    Outstanding h c q ↔ q = k ∨ Outstanding h next q := by
  cases s with
  | visible id node _ fresh own yes =>
    constructor
    · rintro ⟨unknown,selected⟩
      by_cases same : q = k
      · exact .inl same
      · refine .inr ⟨fun mem => ?_,selected⟩
        have mem := List.mem_cons.mp mem
        exact unknown (mem.resolve_left same)
    · rintro (rfl | ⟨unknown,selected⟩)
      · refine ⟨fresh,?_⟩
        rw [id]
        exact (own_visible node own).mpr yes
      · exact ⟨fun known => unknown (.tail _ known),selected⟩

theorem Walk.outstanding (w : Walk still h c ks t) (full : Complete h c) (name : Text) :
    name ∈ ks ↔ Outstanding h c name := by
  induction w with
  | done s =>
    cases s with
    | stop endOf =>
      constructor
      · intro mem; cases mem
      · rintro ⟨_,_,_,_,_,id,_⟩
        rw [endOf] at id
        cases id
  | skip s _ ih => exact (ih (full.skip s)).trans (s.skip_outstanding full).symm
  | emit s update _ ih =>
    cases update
    rw [List.mem_cons,ih (full.emit s)]
    exact s.emit_outstanding.symm

theorem Walk.exact (id : ObjectId) (w : Walk still h (start id) ks t) :
    t = h ∧ ks.Nodup ∧ ∀ name, name ∈ ks ↔ Visible h (some id) name := by
  refine ⟨w.unchanged,w.once,fun name => (w.outstanding (starting h id) name).trans ?_⟩
  exact ⟨And.right,fun selected => ⟨fun p => (by cases p),selected⟩⟩

theorem enumeration {id : ObjectId} {fuel : Nat}
    (ok : run still fuel h (start id) = some (ks,t)) :
    t = h ∧ ks.Nodup ∧ ∀ name, name ∈ ks ↔
      ∃ n owner d, Search h id (.string name) n (some ⟨owner,d⟩) ∧ d.enumerable = true := by
  obtain ⟨env,once,iff⟩ := Walk.exact id (sound ok)
  refine ⟨env,once,fun name => (iff name).trans ?_⟩
  constructor
  · rintro ⟨root,n,owner,d,base,lookup,visible⟩
    cases base
    exact ⟨_,_,_,lookup,visible⟩
  · rintro ⟨n,owner,d,lookup,visible⟩
    exact ⟨_,_,_,_,rfl,lookup,visible⟩

end JsProof.Objects.ForIn

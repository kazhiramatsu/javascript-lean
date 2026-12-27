import ObjectForInWalk

/-!
For an unchanged heap, string-key membership in the result is
determined by the first matching descriptor in ordinary Search, even
for inherited accessors. No getter invocation is part of enumeration.
A snapshot can be incomplete on a later heap, hence the separate
invariant below is restricted to unchanged steps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)

variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object} {k : Text}

def Visible (h : Heap S) (base : Option ObjectId) (k : Text) : Prop :=
  ∃ root fuel owner d, base = some root ∧
    Search h root (.string k) fuel (some ⟨owner,d⟩) ∧ d.enumerable = true

theorem own_visible {d} (node : h.node i = some o) (own : o.own (.string k) = some d) :
    Visible h (some i) k ↔ d.enumerable = true := by
  constructor
  · rintro ⟨root,fuel,owner,entry,id,search,yes⟩
    cases id
    cases search with
    | own same property =>
      have eq := Option.some.inj (same.symm.trans node)
      subst o
      have descriptor := Option.some.inj (own.symm.trans property)
      exact descriptor.symm ▸ yes
    | parent same missing _ _ =>
      have eq := Option.some.inj (same.symm.trans node)
      subst o
      rw [missing] at own
      cases own
  · intro yes
    exact ⟨i,1,i,d,rfl,.own node own,yes⟩

theorem parent_visible (node : h.node i = some o) (missing : o.own (.string k) = none) :
    Visible h (some i) k ↔ Visible h o.prototype k := by
  constructor
  · rintro ⟨root,fuel,owner,d,id,search,yes⟩
    cases id
    cases search with
    | own same property =>
      have eq := Option.some.inj (same.symm.trans node)
      subst o
      rw [missing] at property
      cases property
    | parent same _ parent next =>
      have eq := Option.some.inj (same.symm.trans node)
      subst o
      exact ⟨_,_,owner,d,parent,next,yes⟩
  · rintro ⟨parent,fuel,owner,d,proto,search,yes⟩
    exact ⟨i,fuel+1,owner,d,rfl,.parent node missing proto search,yes⟩

/-- Untouched objects still have a complete list of their unvisited keys. -/
def Complete (h : Heap S) (c : Cursor) : Prop :=
  ∀ i o, c.base = some i → h.node i = some o →
    ∀ q, q ∉ c.seen → (o.own (.string q)).isSome = true → q ∈ c.keys o

theorem starting (h : Heap S) (id : ObjectId) : Complete h (start id) :=
  fun _ o _ _ q _ yes => (names_iff o q).mpr yes

variable {c next : Cursor} {ks : List Text}

theorem Complete.follow (full : Complete h c)
    (id : c.base = some i) (node : h.node i = some o) (keys : c.keys o = k::ks)
    {q : Text} (unseen : q ∉ c.seen) (present : (o.own (.string q)).isSome = true)
    (different : q ≠ k) : q ∈ ks := by
  have inside := full _ _ id node q unseen present
  rw [keys,List.mem_cons] at inside
  exact inside.resolve_left different

theorem Complete.mark (full : Complete h c)
    (id : c.base = some i) (node : h.node i = some o) (keys : c.keys o = k::ks) :
    Complete h (c.mark k ks) := by
  intro j p base hit q unseen present
  have eq := Option.some.inj (id.symm.trans base)
  subst j
  have same := Option.some.inj (node.symm.trans hit)
  subst p
  exact full.follow id node keys (fun known => unseen (.tail _ known)) present
    (fun same => unseen (List.mem_cons.mpr (.inl same)))

theorem Complete.skip (full : Complete h c) (s : Step h c (.skip next)) :
    Complete h next := by
  cases s with
  | parent => exact fun _ o _ _ q _ yes => (names_iff o q).mpr yes
  | hidden id node keys _ _ _ => exact full.mark id node keys
  | visited id node keys seen =>
    intro j p base hit q unseen present
    have eq := Option.some.inj (id.symm.trans base)
    subst j
    have same := Option.some.inj (node.symm.trans hit)
    subst p
    exact full.follow id node keys unseen present (fun same => unseen (same.symm ▸ seen))
  | removed id node keys _ missing =>
    intro j p base hit q unseen present
    have eq := Option.some.inj (id.symm.trans base)
    subst j
    have same := Option.some.inj (node.symm.trans hit)
    subst p
    apply full.follow id node keys unseen present
    intro eq
    rw [eq,missing] at present
    cases present

theorem Complete.emit (full : Complete h c) (s : Step h c (.emit k next)) :
    Complete h next := by
  cases s with
  | visible id node keys _ _ _ => exact full.mark id node keys

theorem Complete.absent (full : Complete h c)
    (id : c.base = some i) (node : h.node i = some o) (keys : c.keys o = [])
    (unseen : k ∉ c.seen) : o.own (.string k) = none := by
  cases own : o.own (.string k) with
  | none => rfl
  | some d =>
    have inside := full _ _ id node k unseen (by rw [own]; rfl)
    rw [keys] at inside
    cases inside

end JsProof.Objects.ForIn

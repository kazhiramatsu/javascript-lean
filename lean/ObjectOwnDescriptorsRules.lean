import ObjectOwnDescriptors

/-! Neither enumerability nor prototype lookup affects membership in
the descriptor map. A returned getter or setter is stored as a value
in the descriptor bag, and is never called by this algorithm. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.OwnDescriptors
variable {S : Type} {bag : Descriptor → Object} {src r b o : Object} {ks : List Key}
  {h t : Heap S} {proto i : ObjectId} {key : Key} {desc : Descriptor}

theorem Steps.frame (ok : Steps bag src ks h r b t) (old : h.node i = some o) :
    t.node i = some o := by
  induction ok with
  | done => exact old
  | skip _ _ ih => exact ih old
  | next _ alloc _ ih =>
    cases alloc
    exact ih (Heap.allocate_preserves old _)

theorem fresh_ne (seen : h.node i = some o) (a : Object) : (h.allocate a).1 ≠ i := by
  intro eq
  have empty := h.allocate_fresh a
  rw [eq,seen] at empty
  cases empty

theorem Built.frame (ok : Built proto bag h src i t) {j : ObjectId}
    (old : h.node j = some o) : t.node j = some o := by
  obtain ⟨u,b,s,alloc,steps,rfl⟩ := ok
  cases alloc
  have ne : j ≠ h.nodes.length := Ne.symm (fresh_ne old (blank proto))
  rw [Heap.node_setNode_other _ ne]
  exact steps.frame (Heap.allocate_preserves old _)

theorem Steps.absent (ok : Steps bag src ks h r b t)
    (missing : src.own key = none) (start : r.own key = none) : b.own key = none := by
  induction ok with
  | done => exact start
  | skip _ _ ih => exact ih start
  | @next k d _ _ _ _ _ _ _ own _ _ ih =>
    have ne : key ≠ k := by intro eq; rw [eq,own] at missing; cases missing
    apply ih
    rw [Object.own_put_other _ ne,start]

def Has (h : Heap S) (r : Object) (key : Key) (d : Object) (except : ObjectId) : Prop :=
  ∃ j, j ≠ except ∧ r.own key = some (.fresh (.object j)) ∧ h.node j = some d

theorem Steps.present (ok : Steps bag src ks h r b t)
    (own : src.own key = some desc) (live : h.node i = some o)
    (pending : key ∈ ks ∨ Has h r key (bag desc) i) : Has t b key (bag desc) i := by
  induction ok with
  | done => rcases pending with no|yes; cases no; exact yes
  | @skip k _ _ _ _ _ missing _ ih =>
    apply ih live
    rcases pending with (mem|has)
    · cases mem with
      | head => rw [own] at missing; cases missing
      | tail _ tail => exact .inl tail
    · exact .inr has
  | @next k d _ _ _ _ _ _ _ seen alloc _ ih =>
    cases alloc
    apply ih (Heap.allocate_preserves live _)
    by_cases eq : key = k
    · subst k
      rw [own] at seen
      cases seen
      exact .inr ⟨_,fresh_ne live _,Object.own_put _ _ _,Heap.node_allocate _ _⟩
    · rcases pending with mem|⟨j,ne,rj,hj⟩
      · cases mem with
        | head => exact False.elim (eq rfl)
        | tail _ tail => exact .inl tail
      · exact .inr ⟨j,ne,(Object.own_put_other _ eq _).trans rj,Heap.allocate_preserves hj _⟩

theorem Built.fields (ok : Built proto bag h src i t) :
    ∃ result, t.node i = some result ∧
      (∀ q, src.own q = none → result.own q = none) ∧
      (∀ q d, src.own q = some d → Has t result q (bag d) i) := by
  obtain ⟨u,b,s,alloc,steps,rfl⟩ := ok
  cases alloc
  refine ⟨b,Heap.node_setNode (steps.frame (h.node_allocate _)) b,?_,?_⟩
  · exact fun _ missing => steps.absent missing rfl
  · intro q d found
    have mem := (src.mem_ownKeys q).mpr (by rw [found]; rfl)
    obtain ⟨j,ne,put,node⟩ := steps.present found (h.node_allocate _) (.inl mem)
    exact ⟨j,ne,put,(Heap.node_setNode_other _ ne _).trans node⟩

end JsProof.Objects.OwnDescriptors

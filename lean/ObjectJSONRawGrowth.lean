import ObjectJSONRawBrand

/-! Frame law for allocating subexpressions. Reserving a container
before its children keeps its identity distinct from every raw
object they allocate. Committing at that identity cannot forge a
brand, overwrite a frozen record or change any prior node. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONRaw

structure Grows (s t : State) : Prop where
  coherent : Coherent t
  prior : ∀ i o, s.node i = some o → t.node i = some o ∧
    isRaw t (.object i) = isRaw s (.object i)

theorem Grows.refl {s} (valid : Coherent s) : Grows s s :=
  ⟨valid,fun _ _ h => ⟨h,rfl⟩⟩

theorem Grows.trans {s t u} (a : Grows s t) (b : Grows t u) : Grows s u := by
  refine ⟨b.coherent,?_⟩
  intro i o old
  obtain ⟨middle,slot₁⟩ := a.prior i o old
  obtain ⟨final,slot₂⟩ := b.prior i o middle
  exact ⟨final,slot₂.trans slot₁⟩

theorem growth {s : State} (valid : Coherent s) (xs : Values.Text) :
    Grows s (create s xs).2 := by
  refine ⟨preserves valid xs,?_⟩
  intro i o old
  have fresh : i ≠ s.nodes.length := by
    intro h
    have free : s.node i = none := h.symm ▸ s.allocate_fresh o
    rw [old] at free
    cases free
  refine ⟨(created s xs).2.2.2 i o old,?_⟩
  change member i (s.nodes.length :: s.extra) = member i s.extra
  rw [member,decide_eq_false fresh,Bool.false_or]

theorem reserve_growth {s : State} (valid : Coherent s) (o : Object) :
    Grows s (s.allocate o).2 :=
  ⟨unchanged valid o,fun _ _ old => ⟨Heap.allocate_preserves old o,rfl⟩⟩

theorem commit_growth {s t : State} {o : Object} (valid : Coherent s)
    (filled : Grows (s.allocate o).2 t) (out : Object) :
    let i := (s.allocate o).1
    (t.setNode i out).node i = some out ∧
    isRaw (t.setNode i out) (.object i) = false ∧
    Grows s (t.setNode i out) := by
  let i := (s.allocate o).1
  obtain ⟨here,brand⟩ := filled.prior i o (s.node_allocate o)
  have absent := brand.trans (ordinary valid o)
  refine ⟨Heap.node_setNode here out,absent,?_,?_⟩
  · intro j raw
    have different : j ≠ i := by
      intro h
      subst j
      change isRaw t (.object i) = true at raw
      rw [absent] at raw
      cases raw
    rw [Heap.node_setNode_other _ different]
    exact filled.coherent j raw
  · intro j obj old
    have different : j ≠ i := by
      intro h
      rw [h,s.allocate_fresh o] at old
      cases old
    rw [Heap.node_setNode_other _ different]
    exact filled.prior j obj (Heap.allocate_preserves old o)

end JsProof.Objects.JSONRaw

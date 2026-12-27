import ObjectLineage

/-!
The exact reason for each abrupt prototype query. Distinguish a
non-object argument, a nullish receiver and an unsupported conversion.
An unknown heap node cannot be mistaken for a TypeError.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Lineage

variable {S : Type} {r : Boxing.Realm S} {h t : Heap S} {v : Value}

def Nullish (v : Value) : Prop := v = .undef ∨ v = .primitive .null

def Kept (before after : Heap S) : Prop :=
  ∀ j o, before.node j = some o → after.node j = some o

theorem coercion_cases (r : Boxing.Realm S) (h : Heap S) (v : Value) :
    (Nullish v ∧ coerce r h v = some (.typeError,h)) ∨ coerce r h v = none ∨
    ∃ i t, coerce r h v = some (.normal i,t) ∧ Kept h t := by
  have box (request : Assign.toObject v = Assign.ask (.box v)) :
      coerce r h v = none ∨ ∃ i t, coerce r h v = some (.normal i,t) ∧ Kept h t := by
    have branch : Boxing.fresh r .valueOf v = none := rfl
    rw [coerce,Boxing.run,branch]
    dsimp only
    rw [request,Assign.ask,Assign.Plan.run,Assign.Request.invoke]
    cases built : Assign.wrapper r.wrapperPrototype v with
    | none =>
      have missing : r.ops.box h v = none := by
        change Assign.freshBox _ _ _ _ = _
        rw [Assign.freshBox,built]
        rfl
      rw [missing]
      exact .inl rfl
    | some o =>
      let t := {(h.allocate o).2 with extra := r.remember h.extra h.nodes.length v}
      have normal : r.ops.box h v = some (.normal h.nodes.length,t) := by
        change Assign.freshBox _ _ _ _ = _
        rw [Assign.freshBox,built]
        rfl
      rw [normal]
      exact .inr ⟨_,t,rfl,fun _ _ node => Heap.allocate_preserves node o⟩
  cases v with
  | object i => exact .inr (.inr ⟨i,h,rfl,fun _ _ node => node⟩)
  | symbol _ => exact .inr (box rfl)
  | primitive x =>
    cases x with
    | null => exact .inl ⟨.inr rfl,rfl⟩
    | undef => exact .inl ⟨.inl rfl,rfl⟩
    | _ => exact .inr (box rfl)

theorem reflect_error :
    reflectGet h v = some (.typeError,t) ↔ (∀ i, v ≠ .object i) ∧ t = h := by
  constructor
  · intro observed
    have bad : ∀ i, v ≠ .object i := by
      intro i eq
      subst v
      obtain ⟨_,_,impossible⟩ := direct_iff.mp observed
      cases impossible
    rw [reflect_primitive h bad] at observed
    cases observed
    exact ⟨bad,rfl⟩
  · rintro ⟨bad,rfl⟩
    exact reflect_primitive _ bad

theorem object_error :
    objectGet r h v = some (.typeError,t) ↔ Nullish v ∧ t = h := by
  constructor
  · intro observed
    rw [objectGet] at observed
    rcases coercion_cases r h v with ⟨bad,ran⟩ | unsupported | ⟨i,u,ran,_⟩
    · rw [ran] at observed
      cases observed
      exact ⟨bad,rfl⟩
    · rw [unsupported] at observed
      cases observed
    · rw [ran] at observed
      have impossible : direct u i = some (.typeError,t) := observed
      obtain ⟨_,_,eq⟩ := direct_iff.mp impossible
      cases eq
  · rintro ⟨bad,rfl⟩
    exact (nullish r _ 0 bad).1

theorem receiver_error {input : Value} :
    isPrototypeOf r h v input = some (.typeError,t) ↔
      (∃ i, input = .object i) ∧ Nullish v ∧ t = h := by
  constructor
  · intro observed
    cases input with
    | primitive _ | symbol _ => cases observed
    | object i =>
      rw [isPrototypeOf] at observed
      rcases coercion_cases r h v with ⟨bad,ran⟩ | unsupported | ⟨j,u,ran,_⟩
      · rw [ran] at observed
        cases observed
        exact ⟨⟨i,rfl⟩,bad,rfl⟩
      · rw [unsupported] at observed
        cases observed
      · rw [ran] at observed
        change (contains u i j).bind (fun b => some (Completion.normal b,u)) = _ at observed
        obtain ⟨_,_,bad⟩ := Assign.bind_some_iff.mp observed
        cases bad
  · rintro ⟨⟨i,rfl⟩,bad,rfl⟩
    exact (nullish r _ i bad).2

end JsProof.Objects.Lineage

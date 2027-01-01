import Test262FunctionMetadataFacts

/-!
Recover the checker's exact final heap from the relational property-helper
specification. A successful assignment probe restores the descriptor and
then deletes it. A failed assignment must have read back a different value.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadataComposition
open Values Objects FunctionMetadata
open Classes (Memory)
open Classes.WithProperties (trip trial trip_probe)

variable {h after other : Store} {i : ObjectId} {k : Key} {old test : JSVal}
  {call : Calls Memory} {w e : Bool}

theorem write_unique
    (a : Properties.WriteProbe call h i k old test w after)
    (b : Properties.WriteProbe call h i k old test w other) : after = other := by
  obtain ⟨_,_,left,_,_,restoreA⟩ := a
  obtain ⟨_,_,right,_,_,restoreB⟩ := b
  cases (Prod.mk.inj (left.deterministic right)).2
  rcases restoreA with ⟨rfl,a⟩ | ⟨rfl,rfl⟩
  · rcases restoreB with ⟨_,b⟩ | ⟨no,_⟩
    · exact (Prod.mk.inj (a.deterministic b)).2
    · cases no
  · rcases restoreB with ⟨no,_⟩ | ⟨_,rfl⟩
    · cases no
    · rfl

theorem probe_unique
    (a : Properties.Probed call h i k old test w after)
    (b : Properties.Probed call h i k old test w other) : after = other := by
  obtain ⟨_,_,_,_,_,_,_,_,left,_,_,endA,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,right,_,_,endB,_⟩ := b
  cases write_unique left right
  exact (Prod.mk.inj (Option.some.inj (endA.symm.trans endB))).2

theorem method_unique
    (a : Classes.WithProperties.Probe call h i k old test e after)
    (b : Classes.WithProperties.Probe call h i k old test e other) : after = other := by
  obtain ⟨_,_,_,_,_,_,_,_,left,_,_,endA,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,right,_,_,endB,_⟩ := b
  cases write_unique left right
  exact (Prod.mk.inj (Option.some.inj (endA.symm.trans endB))).2

theorem readonly_distinct
    (a : Properties.Probed call h i k old test false after) : old ≠ test := by
  obtain ⟨_,_,_,_,node,own,get,_,⟨_,_,write,read,diff,_⟩,_⟩ := a
  have denied : Objects.Set call h i k test (.object i) 1 (.normal false,h) :=
    ⟨_,.own node own,.readonly⟩
  cases (Prod.mk.inj (denied.deterministic write)).2
  cases Completion.normal.inj (Prod.mk.inj (get.deterministic read)).1
  intro eq
  cases diff.symm.trans ((Properties.same_iff _ _).mpr eq)

theorem inspect_iff {q : Request} :
    inspect h i q = some (old,after) ↔ Inspected h i q old after := by
  refine ⟨inspected,?_⟩
  intro ok
  let noCall : Calls Memory := fun _ _ _ heap => (.typeError,heap)
  cases ok with
  | metadata value label w e c proved =>
    have p := proved noCall
    have ne := readonly_distinct p
    obtain ⟨o,_,_,_,node,own,_⟩ := p
    cases probe_unique (proved noCall) (readonly_probe node own ne noCall)
    rw [inspect,node,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [value]
    dsimp only
    rw [ite_eq_left ⟨label,w,e,c,own,ne⟩]
    rfl
  | method value w e c chosen proved =>
    obtain ⟨o,_,_,_,node,own,_⟩ := proved noCall
    cases method_unique (proved noCall) (trip_probe noCall node own _)
    rw [inspect,node,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [value]
    dsimp only
    rw [own,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [ite_eq_left ⟨w,e,c⟩,chosen]
    rfl

end JsProof.Test262.FunctionMetadataComposition

import Test262RegExpFactoryCheck

/-! Both observations belong to the same sequential execution.
No assertion can be justified by restarting with a fresh heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory

def check (p : Program) : Bool :=
  let result := do
    let r ← start p
    let t ← twice p r
    let (a,u) ← beginLoop p t
    let v ← loop p a u
    query p v a
  decide (result = some p.sameSlot)

def Verified (p : Program) :=
  ∃ r t a u v, Ready p r ∧ Compared p r t ∧ Begun p t a u ∧
    Finished p a u v ∧ Distinct v a p.count ∧ Answer p v a

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  obtain ⟨r,h,rest⟩ := Objects.Assign.bind_some_iff.mp (of_decide_eq_true ok)
  obtain ⟨t,x,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,u⟩,y,rest⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨v,z,done⟩ := Objects.Assign.bind_some_iff.mp rest
  have b := begun y
  have f := finished z
  have d := f.iterations.distinct b.different
  exact ⟨r,t,a,u,v,ready h,compared x,b,f,d,answer d done⟩

end JsProof.Test262.RegExpFactory

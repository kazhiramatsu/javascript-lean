import Test262AsyncPatternThrowSyntax

/-! Evaluate the call argument in the outer environment. Only after a
    successful evaluation is the parameter environment installed. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action commands entryState initial expression publishHolder
  Sequence sequence_iff scope log normal_bind bind_normal_iff)

abbrev Store := Destructuring.State
abbrev Val := Destructuring.Value

def prepare (p : Program) : Action Val := do
  commands initial p.setup
  publishHolder p.form.site
  let value ← expression "" p.argument
  log .invoked
  scope p.call
  return value

structure Prepared (p : Program) (v : Val) (s : Store) : Prop where
  selected : AsyncParams.select p.form.model p.signature = some (.object 4)
  path : ∃ start receiver before,
    Sequence initial (entryState p.call) p.setup start ∧
    (publishHolder p.form.site).run start = some (.ok (),receiver) ∧
    (expression "" p.argument).run receiver = some (.ok v,before) ∧
    (scope p.call).run (before.push .invoked) = some (.ok (),s)

theorem prepare_iff {p : Program} {v : Val} {s : Store} :
    (prepare p).run (entryState p.call) = some (.ok v,s) ↔ Prepared p v s := by
  rw [prepare]
  constructor
  · intro ok
    obtain ⟨_,start,setup,rest⟩ := bind_normal_iff.mp ok
    obtain ⟨_,receiver,owner,rest⟩ := bind_normal_iff.mp rest
    obtain ⟨value,before,actual,rest⟩ := bind_normal_iff.mp rest
    obtain ⟨_,atCall,logged,rest⟩ := bind_normal_iff.mp rest
    obtain ⟨_,ready,env,done⟩ := bind_normal_iff.mp rest
    have first : (log .invoked).run before = some (.ok (),before.push .invoked) := rfl
    rw [first] at logged
    cases logged
    have last : (pure value : Action Val).run ready = some (.ok value,ready) := rfl
    rw [last] at done
    cases done
    exact ⟨selected _,start,receiver,before,sequence_iff.mp setup,owner,actual,env⟩
  · rintro ⟨_,start,receiver,before,setup,owner,actual,env⟩
    rw [normal_bind (sequence_iff.mpr setup),normal_bind owner,normal_bind actual]
    exact bind_normal_iff.mpr ⟨(),before.push .invoked,rfl,
      bind_normal_iff.mpr ⟨(),s,env,rfl⟩⟩

theorem Prepared.unique {p : Program} {v w : Val} {s t : Store}
    (a : Prepared p v s) (b : Prepared p w t) : v = w ∧ s = t := by
  cases (prepare_iff.mpr a).symm.trans (prepare_iff.mpr b)
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncPatternThrow

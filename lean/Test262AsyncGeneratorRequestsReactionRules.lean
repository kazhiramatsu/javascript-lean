import Test262AsyncGeneratorRequestsGatherRules

/-!
Dispatch requires the exact iterator result or a live aggregate slot.
The log records one source occurrence per accepted delivery, whether its
result is ordinary or abrupt.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Dispatch (fresh : Nat) (s : Actor) : Job → Actor → Ops → Prop
  | resume {slot id r t ops} : Resume s.stream fresh id r t ops →
      Dispatch fresh s (.resume slot id,r) ⟨t,s.log⟩ ops
  | callback {child} {c : Expect} {r v d t ops} : Inspection s c.request r v d →
      Callback fresh s child c v d t ops → Dispatch fresh s (.callback child c,r) t ops
  | awaitValue {cap} {x : SelectionJob} {xs r v d t ops} : Inspection s x.request r v d →
      Choice s cap x xs v d t ops → Dispatch fresh s (.awaitValue cap x xs,r) t ops
  | collect {slot child cap r t ops} : slot ∈ s.log.waiting →
      Gather s slot child cap r t ops → Dispatch fresh s (.collect slot child cap,r) t ops
  | finish {slot child method r t ops} : Report s child method r t ops →
      Dispatch fresh s (.finish slot child method,r) t ops

theorem member_iff {slot : Nat} {xs : List Nat} :
    xs.contains slot = true ↔ slot ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons x xs ih =>
    change List.elem slot (x::xs) = true ↔ _
    rw [List.elem]
    cases eq : slot == x with
    | true =>
      have e := Nat.eq_of_beq_eq_true eq
      subst x
      exact ⟨fun _ => .head _,fun _ => rfl⟩
    | false =>
      constructor
      · intro m
        exact .tail _ (ih.mp m)
      · intro m
        cases m with
        | head => exact False.elim (Bool.noConfusion ((Nat.beq_refl _).symm.trans eq))
        | tail _ m => exact ih.mpr m

theorem dispatch_iff {fresh s j t ops} :
    dispatch fresh s j = some (t,ops) ↔ Dispatch fresh s j t ops := by
  constructor
  · intro ok
    obtain ⟨k,r⟩ := j
    cases k with
    | resume slot id =>
      rw [dispatch] at ok
      obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some ok
      cases h
      exact .resume (resume_iff.mp step)
    | callback child c =>
      rw [dispatch] at ok
      obtain ⟨⟨_,_⟩,read,h⟩ := AsyncEdge.bind_some ok
      exact .callback (inspect_iff.mp read) (callback_iff.mp (Option.some.inj h))
    | awaitValue cap x xs =>
      rw [dispatch] at ok
      obtain ⟨⟨_,_⟩,read,h⟩ := AsyncEdge.bind_some ok
      exact .awaitValue (inspect_iff.mp read) (choice_iff.mp (Option.some.inj h))
    | collect slot child cap =>
      rw [dispatch] at ok
      obtain ⟨_,mem,h⟩ := AsyncEdge.bind_some ok
      exact .collect (member_iff.mp (AsyncEdge.guard_true mem)) (gather_iff.mp (Option.some.inj h))
    | finish slot child method =>
      exact .finish (report_iff.mp (Option.some.inj ok))
  · intro h
    cases h with
    | resume ok => rw [dispatch,resume_iff.mpr ok]; rfl
    | callback i step => rw [dispatch,inspect_iff.mpr i]; exact congrArg some (callback_iff.mpr step)
    | awaitValue i step => rw [dispatch,inspect_iff.mpr i]; exact congrArg some (choice_iff.mpr step)
    | collect mem step =>
      rw [dispatch,AsyncEdge.allowed (member_iff.mpr mem)]
      exact congrArg some (gather_iff.mpr step)
    | finish step => exact congrArg some (report_iff.mpr step)

inductive Reaction (fresh : Nat) (s : State) (j : Job) : State → Ops → Prop
  | record {a ops} : Dispatch fresh s.actor j a ops →
      Reaction fresh s j ⟨a,s.history ++ [site j]⟩ ops

theorem reaction_iff {fresh s j t ops} :
    advance fresh s j = some (t,ops) ↔ Reaction fresh s j t ops := by
  constructor
  · intro ok
    unfold advance at ok
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some ok
    cases h
    exact .record (dispatch_iff.mp step)
  · rintro ⟨h⟩
    rw [advance,dispatch_iff.mpr h]
    rfl

end JsProof.Test262.AsyncGeneratorRequests

import FlowArgumentCallsBody

/-! A generator retains the list across suspension. Entry consumes the
    list once. A completed activation cannot enter again, regardless of
    the result of any body assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open ArgumentCalls (enter start Enters checked counter)

def saveArguments (kind : ArgumentCalls.Kind) (xs : List V) : Code Unit :=
  .read fun s => .write {s with stage := start kind xs} (.done ())

def resume (next : Bool) : Code (List V) :=
  .read fun s => match enter s.stage next with
    | some (ys,.completed) => .write {s with stage := .completed} (.done ys)
    | _ => .blocked "invalid generator request"

def invoke (kind : ArgumentCalls.Kind) (xs : List V) (next : Bool) (checks : List Check) : Code Bool :=
  (saveArguments kind xs).bind fun _ =>
    (resume next).bind fun args => body args checks

variable {kind : ArgumentCalls.Kind} {xs ys : List V} {next ok : Bool} {s t : State}
  {checks : List Check}

theorem save_iff :
    Runs machine (saveArguments kind xs) s () t ↔ {s with stage := start kind xs} = t := by
  rw [saveArguments,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

theorem resume_iff :
    Runs machine (resume next) s ys t ↔ enter s.stage next = some (ys,.completed) ∧
      {s with stage := .completed} = t := by
  unfold resume
  rw [Runs.read_iff]
  cases enter s.stage next with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some pair =>
    obtain ⟨vs,st⟩ := pair
    cases st with
    | completed =>
      rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]
      exact Runs.write_iff.trans Runs.done_iff
    | _ =>
      constructor
      · intro bad; cases bad
      · rintro ⟨bad,_⟩; cases bad

theorem saved_iff :
    Runs machine (resume next) {s with stage := start kind xs} ys t ↔
      Enters xs kind next ys ∧ {s with stage := .completed} = t :=
  resume_iff.trans (and_congr_left' ArgumentCalls.enter_iff)

theorem invoke_iff :
    Runs machine (invoke kind xs next checks) s ok t ↔
      Enters xs kind next xs ∧ checked xs checks = ok ∧
      t = {s with count := counter s.count ok, stage := .completed} := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,stage,tail⟩
    obtain rfl := save_iff.mp stage
    obtain ⟨args,v,enter,ran⟩ := Runs.bind_iff.mp tail
    obtain ⟨entry,rfl⟩ := saved_iff.mp enter
    cases entry.forwarded
    exact ⟨entry,body_iff.mp ran⟩
  · rintro ⟨entry,result,rfl⟩
    exact ⟨(),_,save_iff.mpr rfl,Runs.bind_iff.mpr
      ⟨_,_,saved_iff.mpr ⟨entry,rfl⟩,body_iff.mpr ⟨result,rfl⟩⟩⟩

theorem no_reentry (ran : Runs machine (invoke kind xs next checks) s ok t)
    (again : Bool) (u : State) (args : List V) : ¬ Runs machine (resume again) t args u := by
  obtain ⟨_,_,rfl⟩ := invoke_iff.mp ran
  intro bad
  have h := (resume_iff.mp bad).1
  change enter .completed again = _ at h
  rw [ArgumentCalls.no_reentry] at h
  cases h

end JsProof.Test262.ArgumentCallsComposition

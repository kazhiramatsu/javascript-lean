import FlowClassSlotScan

/-! Do not execute an illegal assignment. The VM validates the
    calling context and checks the scanned target under the required mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentContexts.ContextFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open ArgumentScripts.MapFlow (Code)

open Negative.Targets

def call : Context → Code Unit
  | .callback => .done ()
  | .immediate _ vs => (ArgumentScripts.MapFlow.inputs vs).bind fun _ => .done ()

theorem call_iff {c s t} :
    Runs machine (call c) s () t ↔ c.ready = true ∧ s = t := by
  cases c with
  | callback =>
    constructor
    · intro ran; cases ran; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | immediate x vs =>
    rw [call,Flow.Runs.bind_iff,Context.ready]
    constructor
    · rintro ⟨args,h,values,done⟩
      obtain ⟨ok,rfl⟩ := (Flow.Linear.returning (ArgumentScripts.MapFlow.inputs_effect ..)).mp values
      cases done
      rw [ok]
      exact ⟨rfl,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases got : vs.mapM scalarValue with
      | none => rw [got] at ok; cases ok
      | some args =>
        exact ⟨args,s,(Flow.Linear.returning
          (ArgumentScripts.MapFlow.inputs_effect ..)).mpr ⟨got,rfl⟩,.done⟩

def reject (strict : Bool) (p : Direct) : Code Unit :=
  (call p.context).bind fun _ =>
  insist (p.code.all (fun c => c < 128)) <|
  (scanCode p.code.length p.inner).bind fun tokens =>
  fetch (place (tokens.filter significant)) fun target =>
  insist (invalid strict (.assign .ordinary) target) (.done ())

theorem rejected {strict p s t} :
    Runs machine (reject strict p) s () t ↔ SyntaxFailure strict p ∧ s = t := by
  rw [reject,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,h,caller,body⟩
    obtain ⟨ready,rfl⟩ := call_iff.mp caller
    obtain ⟨ascii,more⟩ := Flow.Linear.insisting.mp body
    obtain ⟨tokens,u,lex,finish⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨scanned,rfl⟩ := scanned_iff.mp lex
    obtain ⟨target,ok,bad⟩ := Flow.Linear.fetching.mp finish
    obtain ⟨invalid,done⟩ := Flow.Linear.insisting.mp bad
    cases done
    exact ⟨⟨ready,ascii,tokens,target,scanned,ok,invalid_sound invalid⟩,rfl⟩
  · rintro ⟨⟨ready,ascii,tokens,target,scanned,hit,prohibited⟩,rfl⟩
    have bad : invalid strict (.assign .ordinary) target = true := by
      cases ok : invalid strict (.assign .ordinary) target with
      | true => rfl
      | false => exact False.elim (prohibited (invalid_complete ok))
    exact ⟨(),s,call_iff.mpr ⟨ready,rfl⟩,Flow.Linear.insisting.mpr
      ⟨ascii,Flow.Runs.bind_iff.mpr ⟨tokens,s,scanned_iff.mpr ⟨scanned,rfl⟩,
      Flow.Linear.fetching.mpr ⟨target,hit,Flow.Linear.insisting.mpr ⟨bad,.done⟩⟩⟩⟩⟩

end JsProof.Test262.ArgumentContexts.ContextFlow

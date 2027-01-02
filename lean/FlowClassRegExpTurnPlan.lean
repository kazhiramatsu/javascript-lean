import FlowClassRegExpTurnChain

/-! A validator observes the returned object and its heap. Advancing
    happens first and continues to determine the next phase and all effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.TurnFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpSteps.StepFlow (Schedule front)
open RegExpExec (Phase)
open StringScripts (World State)
open StringScripts.StringFlow (V Code)
variable {A : Type} {phase : Phase} {h t : World} {x : A} {r : Reply}
  {xs ys : List A} {p : Schedule}

open AdvanceFlow (old_iff next_iff)
open RegExpExec (Ops)
open RegExpWord (generatorId)
open StringScripts.StringFlow (fire)
variable {m : Flow.PatternProtocol.Methods State Empty Empty} {op : Ops State} {input : Input}
  {observe : Reply → Code Unit} {verified : Reply → Prop} {pad : Padding}

def Checks (observe : Reply → Code Unit) (verified : Reply → Prop) : Prop :=
  ∀ {r t}, Runs machine (observe r) r.heap () t ↔ verified r ∧ t = r.heap

def command (m : Flow.PatternProtocol.Methods State Empty Empty) (op : Ops State)
    (input : Input) (pad : Padding) (phase : Phase) (observe : Reply → Code Unit) : Code Reply :=
  (AdvanceFlow.resume m op generatorId input.request phase pad).bind fun r =>
    (observe r).bind fun _ => .done r

theorem command_iff (valid : Checks observe verified) :
    Runs machine (command m op input pad phase observe) h r t ↔
      Runs machine (AdvanceFlow.resume m op generatorId input.request phase pad) h r r.heap ∧
      verified r ∧ t = r.heap := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨reply,_,called,rest⟩
    obtain ⟨rfl,_⟩ := AdvanceFlow.resume_iff.mp called
    obtain ⟨_,_,checked,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨called,valid.mp checked⟩
  rintro ⟨called,yes,rfl⟩
  exact ⟨r,r.heap,called,.bind (valid.mpr ⟨yes,rfl⟩) .done⟩

theorem flexible (impl : Flow.PatternProtocol.Models machine m op)
    (set : Flow.OrdinaryAccess.Dispatches machine fire op.setter) (valid : Checks observe verified) :
    (∃ pad, Runs machine (command m op input pad phase observe) h r r.heap) ↔
      Returned op input phase h r ∧ verified r := by
  constructor
  · rintro ⟨pad,run⟩
    obtain ⟨call,ok,_⟩ := (command_iff valid).mp run
    exact ⟨((old_iff impl set).mp ⟨pad,call⟩).1,ok⟩
  rintro ⟨reply,ok⟩
  obtain ⟨pad,call⟩ := (old_iff impl set).mpr ⟨reply,rfl⟩
  exact ⟨pad,(command_iff valid).mpr ⟨call,ok,rfl⟩⟩

theorem canonical (impl : Flow.PatternProtocol.Models machine m op)
    (set : Flow.OrdinaryAccess.Dispatches machine fire op.setter) (valid : Checks observe verified) :
    Runs machine (command m op input {} phase observe) h r r.heap ↔
      RegExpActions.next op input phase h = some r ∧ verified r := by
  rw [command_iff valid,next_iff impl set]
  exact ⟨fun ⟨⟨eq,_⟩,hit,_⟩ => ⟨eq,hit⟩,fun ⟨eq,hit⟩ => ⟨⟨eq,rfl⟩,hit,rfl⟩⟩

end JsProof.Test262.RegExpActions.TurnFlow

import FlowClassStringDescriptor
import FlowClassStringGuardArguments
import FlowClassStringAssert
import Test262StringRegExp

/-! Run the actual descriptor conversion and definition on the symbol key. Record the resulting getter identity or the undefined data property separately from the update. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRegExp.RegExpFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State getter matchKey)
open StringScripts.StringFlow (Code standard standard_models assertResult assert_effect observed_iff)
open DescriptorFlow (attributesPlan attributes_effect defineAt installed_iff)
open StringGuard.GuardFlow (literal literal_effect heap)

theorem shape_iff {i attr h} : shape h i attr = true ↔ Own h i attr := by
  refine ⟨shape_sound,?_⟩
  intro own
  unfold shape
  cases own with
  | undef node prop => rw [node,Option.bind_some,prop]; rfl
  | throwing node prop get => rw [node,Option.bind_some,prop]; dsimp only; rw [get]; rfl

def change (i : ObjectId) : Option Attribute → Code Unit
  | none => .done ()
  | some a =>
    (attributesPlan a).bind fun j =>
    (defineAt i matchKey j).bind fun _ =>
      .read fun t => expectTrue (shape t i a)

theorem change_iff {i a h t} :
    Flow.Runs machine (change i a) h () t ↔ Patched h i a t := by
  cases a with
  | none => exact ⟨fun run => by cases run; exact .same,fun p => by cases p; exact .done⟩
  | some a =>
    rw [change,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨j,r,applied,rest⟩
      have set := Flow.Linear.runs_iff.mp applied
      rw [attributes_effect,Option.some.injEq] at set
      have ij := congrArg Prod.fst set
      have rh := congrArg Prod.snd set
      dsimp only at ij rh
      cases ij
      cases rh
      obtain ⟨_,_,wrote,seen⟩ := Flow.Runs.bind_iff.mp rest
      rw [Flow.Runs.read_iff] at seen
      obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp seen
      obtain ⟨d,u,before,after,desc,valid,hit,ch,node,eq⟩ := installed_iff.mp wrote
      exact .set ⟨d,u,before,after,desc,valid,hit,ch,node,eq,ch.frame.1,ch.frame.2.2⟩
        (shape_iff.mp ok)
    intro p
    cases p with
    | set inst own =>
      obtain ⟨d,u,before,after,desc,valid,hit,ch,node,eq,_,_⟩ := inst
      exact ⟨_,_,Flow.Linear.runs_iff.mpr (attributes_effect a h),Flow.Runs.bind_iff.mpr
        ⟨_,_,installed_iff.mpr ⟨d,u,before,after,desc,valid,hit,ch,node,eq⟩,
          Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨shape_iff.mpr own,rfl⟩)⟩⟩

end JsProof.Test262.StringRegExp.RegExpFlow

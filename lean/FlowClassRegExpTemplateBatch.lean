import FlowClassRegExpTemplateIteration

/-! A private cursor is visible to the iteration, and only the heap of the
    last result escapes into the next loop. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)
open Objects.Iteration
open RegExpDot (owner layout)
open StringScripts (proto)
open Flow.IndexedLoop (walk)

def batchPlan (s : Text) (fs : List Text) (body : Frame → Code Unit) : Code Unit :=
  (acquire fs).bind fun i => .read fun h =>
    (isolate (Indexed.start h i .value) (walk layout (nextBody s body) (values fs))).bind
      fun out => .write out.2.heap (.done ())

theorem batch_iff {body : Frame → Code Unit} {P : Frame → World → World → Prop}
    (impl : ∀ {x h t}, Runs machine (body x) h () t ↔ P x h t) {s fs h t} :
    Runs machine (batchPlan s fs body) h () t ↔ Looped s fs P h t := by
  rw [batchPlan,Runs.bind_iff]
  constructor
  · rintro ⟨i,u,got,later⟩
    cases later with
    | read ran =>
      obtain ⟨⟨⟨⟩,z⟩,_,inside,write⟩ := Runs.bind_iff.mp ran
      obtain ⟨steps,_⟩ := Flow.Linear.isolate_iff.mp inside
      cases write with
      | write done =>
        cases done
        exact ⟨_,_,acquired.mp ⟨_,_,got,rfl⟩,(iterated_iff impl).mp steps,
          Flow.IndexedLoop.exhausted (Flow.VM.execution_iff.mpr steps),rfl⟩
  rintro ⟨w,z,start,steps,_,rfl⟩
  obtain ⟨i,u,got,rfl⟩ := acquired.mpr start
  exact ⟨_,_,got,.read (.bind (Flow.Linear.isolate_iff.mpr
    ⟨(iterated_iff impl).mpr steps,rfl⟩) (.write .done))⟩

def batch (s : Text) (b : Batch) := batchPlan s b.flags (fun x => verify x b.rows)

theorem looped {s b h t} :
    Runs machine (batch s b) h () t ↔ Looped s b.flags (Checked b.rows) h t :=
  batch_iff verified_rows

end JsProof.Test262.RegExpTemplate.TemplateFlow

import FlowTypedDefineView
import FlowTypedRangeSeries

/-! Every key and style starts with a fresh sample and frame. The
physical initializer may choose a canonical store. Each byte order and
all original admissible views remain part of the trial statement. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}
open Flow.Linear (isolate isolate_iff)
open Flow (Runs)
open TypedRangeComposition (sequence_iff)

def fresh (family : Family) (e : Element) (f : Factory) (q : Key) (s : Style) :
    Code Unit Unit :=
  (TypedFill.prepare (source family s) e f false).bind fun _ =>
    (isolate (start family s) (Flow.Series.compile (action ⟨s,family,q⟩) s.steps)).bind
      fun _ => .done ()

def Checks (family : Family) (e : Element) (f : Factory) (q : Key) (s : Style) :=
  ∀ le, ∃ mem t, Trial family s q e f le mem t

theorem fresh_iff :
    (Trace (fresh family e f q s) () () () ∧ Checks family e f q s) ↔
      Observed family s q e f := by
  constructor
  · rintro ⟨_,ok⟩ le
    obtain ⟨mem,t,trial⟩ := ok le
    exact ⟨mem,t,trial_iff.mp trial⟩
  · intro ok
    have all : Checks family e f q s := by
      intro le
      obtain ⟨mem,t,ran⟩ := ok le
      exact ⟨mem,t,trial_iff.mpr ran⟩
    obtain ⟨mem,t,⟨⟨bytes,made,_,_⟩,_,_,actions,_⟩⟩ := all false
    refine ⟨Flow.VM.execution_iff.mpr ?_,all⟩
    rw [fresh,Runs.bind_iff]
    exact ⟨bytes,(),Flow.VM.execution_iff.mp made,Runs.bind_iff.mpr
      ⟨((),t),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp actions,rfl⟩,.done⟩⟩

def groups (family : Family) (e : Element) (f : Factory) :=
  Flow.Series.compile (fun q => Flow.Series.compile (fresh family e f q) loopStyles) refs

def All (family : Family) (e : Element) (f : Factory) :=
  ∀ q ∈ refs, ∀ s ∈ loopStyles, Checks family e f q s

theorem groups_iff :
    (Trace (groups family e f) () () () ∧ All family e f) ↔
      TypedRange.Sequence
        (fun q => TypedRange.Sequence (fun s => Observed family s q e f) loopStyles) refs := by
  rw [groups,TypedArrayVisits.each,sequence_iff]
  constructor
  · rintro ⟨rows,side⟩ q mem
    exact sequence_iff.mpr fun s hit => fresh_iff.mp
      ⟨TypedArrayVisits.each.mp (rows _ mem) s hit,side _ mem _ hit⟩
  · intro ok
    have row := fun q mem s hit => fresh_iff.mpr (sequence_iff.mp (ok q mem) s hit)
    exact ⟨fun q mem => TypedArrayVisits.each.mpr fun s hit => (row q mem s hit).1,
      fun q mem s hit => (row q mem s hit).2⟩

end JsProof.Test262.TypedDefineComposition

import FlowClassRegExpKindTarget

/-! Follow the original read paths before allocation or invocation. Every
    blocked invocation materializes the error object in its own updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpKind.KindFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringFlags (Realm)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpModifier (Source Entered entered)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (check check_effect checked path path_effect resolves)
open PrimitiveDispatch (Mode capable fresh)
open RegExpInvalid (harnessName)

def prepare : Target → Plan Frame
  | .intrinsic x => (observe x.global).bind fun _ =>
      .read fun r => .done ⟨r.heap,intrinsic,x.id⟩
  | .receiver s => build s
  | .attempt s m => (observe harnessName).bind fun _ =>
      (build s).bind fun r => failCall r m

theorem produces {x v u} (ran : Runs machine (prepare x) initial v u) :
    Produced x v ∧ u.heap = v.heap := by
  cases x with
  | intrinsic =>
    obtain ⟨_,t,read,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨hit,rfl⟩ := observe_iff.mp read
    cases Runs.read_iff.mp next
    exact ⟨.intrinsicRef hit,rfl⟩
  | receiver =>
    obtain ⟨_,_,made,rfl⟩ := build_iff.mp ran
    exact ⟨.created (entered made) (plain _ _),rfl⟩
  | attempt s m =>
    obtain ⟨_,t,read,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨hit,rfl⟩ := observe_iff.mp read
    obtain ⟨_,before,alloc,denied⟩ := Runs.bind_iff.mp next
    obtain ⟨_,i,made,rfl⟩ := build_iff.mp alloc
    rw [Flow.Linear.runs_iff,fails] at denied
    cases denied
    exact ⟨.failed hit (entered made) ((plain _ _).1 m) (fresh_error _),rfl⟩

theorem prepared_iff {x v} :
    (∃ u, Runs machine (prepare x) initial v u) ↔ Produced x v := by
  constructor
  · rintro ⟨_,ran⟩
    exact (produces ran).1
  intro ok
  cases ok with
  | intrinsicRef hit =>
    exact ⟨initial,.bind (observe_iff.mpr ⟨hit,rfl⟩) (Runs.read_iff.mpr .done)⟩
  | created entry => exact ⟨_,builds entry⟩
  | @failed s p i t m hit entry =>
    exact ⟨_,.bind (observe_iff.mpr ⟨hit,rfl⟩)
      (.bind (builds entry) (Flow.Linear.runs_iff.mpr (fails ⟨t.heap,scopeAfter initial.scope i s.x.code⟩ i m)))⟩

end JsProof.Test262.RegExpKind.KindFlow

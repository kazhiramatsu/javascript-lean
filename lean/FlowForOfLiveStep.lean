import FlowForOfLiveData
import FlowLinearGuard
import Test262ForOfLiveRun

/-!
Each pull sees the post-mutation collection and leaves it unchanged.
The expected queue shifts before the body guard is tested. A terminal
null therefore prevents the optional mutation for this iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfLiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Live (Atom Sample Collection Edit Changed Edited registered keyedKind)
variable {c d : Collection} {e : Edit} {es fs : List Edit}
open ForOf.Live (Scan Pull Body Goal Iterated)
abbrev World := ForOf.Live.State
abbrev Program := ForOf.Live.Program
variable {s t : World} {out : Scan} {x : Sample} {j n : Nat} {b : Body}
  {xs : List Sample} {p : Program}

def next : Code World Scan :=
  .read fun s => (isolate s.data (pull s.cursor)).bind fun r => .done r.1

theorem next_eq (s : World) :
    effect next s = some (ForOf.Live.pull s.data s.cursor,s) := by
  rw [next,effect,sequence,isolate_eq,pull_eq];rfl

theorem next_iff :
    Trace next s out t ↔ Pull s.data s.cursor out ∧ s = t := by
  rw [Trace,trace_iff,next_eq,Option.some.injEq,Prod.mk.injEq,ForOf.Live.pull_iff]

def commit (es : List Edit) : Code World Unit :=
  .read fun s => (isolate s.data (edit es)).bind fun r =>
    .write {s with data := r.2,count := s.count+1} (.done ())

theorem commit_iff :
    Trace (commit es) s () t ↔ ∃ d, Edited s.data es d ∧
      {s with data := d,count := s.count+1} = t := by
  rw [Trace,Flow.VM.execution_iff,commit,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,d⟩,mid,got,tail⟩
    obtain ⟨tr,rfl⟩ := isolate_iff.mp got
    rw [Flow.Runs.write_iff,Flow.Runs.done_iff] at tail
    exact ⟨d,edit_iff.mp (Flow.VM.execution_iff.mpr tr),tail.2⟩
  · rintro ⟨d,h,rfl⟩
    exact ⟨((),d),s,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (edit_iff.mpr h),rfl⟩,
      .write .done⟩

def body (b : Body) (x : Sample) (j : Nat) : Code World Unit :=
  .read fun s => require (s.expected.current = some x) <|
    .write {s with cursor := j,expected := s.expected.next} <|
    .read fun u => commit (b.edits u.expected)

theorem body_iff :
    Trace (body b x j) s () t ↔ s.expected.current = some x ∧
      ∃ d, Edited s.data (b.edits s.expected.next) d ∧ s.resume j d = t := by
  rw [Trace,Flow.VM.execution_iff,body,Flow.Runs.read_iff,require_iff,
    Flow.Runs.write_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff]
  exact and_congr Iff.rfl commit_iff

theorem skipped (tr : Trace (body b x j) s () t)
    (guarded : b.guarded = true) (empty : s.expected.next.nonNull = false) :
    t = s.resume j s.data := by
  obtain ⟨_,d,edits,rfl⟩ := body_iff.mp tr
  rw [Body.edits,guarded,empty] at edits
  cases edits;rfl

end JsProof.Test262.ForOfLiveComposition

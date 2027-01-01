import FlowTypedSearchCall

/-!
The typed search suite keeps the same view throughout an assertion
sequence. A non-releasing prefix must return a live view. The detach
profile permits exactly one assertion and must end detached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}


def action (host : Bool) (env : Env) (a : Snapshot) (col : Column) (cb : Call) : Code Bool Unit :=
  (assertion env a col cb).bind fun _ =>
    .read fun gone => Flow.Linear.require (gone = host) (.done ())

def series (host : Bool) (env : Env) (a : Snapshot) (col : Column) :=
  Flow.Series.compile (action host env a col)

variable {env : Env} {before after : Bool}

theorem action_iff :
    Trace (action host env a col cb) before () after ↔
      Trace (task env a col cb) before cb.expected.answer host ∧ after = host := by
  rw [Trace,action,Flow.VM.execution_iff,Flow.Runs.bind_iff,← assertion_iff,
    Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,mid,ran,last⟩
    rw [Flow.Runs.read_iff,require_iff] at last
    obtain ⟨rfl,done⟩ := last
    cases done
    exact ⟨ran,rfl⟩
  · rintro ⟨ran,rfl⟩; exact ⟨(),_,ran,.read (require_iff.mpr ⟨rfl,.done⟩)⟩

theorem append :
    Trace (series host env a col (cs ++ ds)) before () after ↔
      ∃ mid, Trace (series host env a col cs) before () mid ∧
        Trace (series host env a col ds) mid () after :=
  Flow.Series.trace_append

theorem first_then :
    Trace (series host env a col (cb::cs)) before () after ↔
      Trace (task env a col cb) before cb.expected.answer host ∧
      Trace (series host env a col cs) host () after := by
  rw [Trace,Flow.VM.execution_iff,series,Flow.Series.cons]
  constructor
  · rintro ⟨mid,head,tail⟩
    obtain ⟨seen,rfl⟩ := action_iff.mp (Flow.VM.execution_iff.mpr head)
    exact ⟨seen,Flow.VM.execution_iff.mpr tail⟩
  · rintro ⟨seen,tail⟩
    exact ⟨host,Flow.VM.execution_iff.mp (action_iff.mpr ⟨seen,rfl⟩),Flow.VM.execution_iff.mp tail⟩

def Batch (col : Column) (a : Snapshot) (host : Bool) (cs : List Call) : Prop :=
  (host = true → cs.length = 1) ∧ (∀ c ∈ cs, Ready a col c) ∧
    ∀ env, Trace (series host env a col cs) false () host

theorem keep_iff :
    Batch col a false (cb::cs) ↔ cb.Proved false col a ∧ Batch col a false cs := by
  constructor
  · rintro ⟨_,ready,ran⟩
    exact ⟨proved_iff.mp ⟨ready cb (.head _),fun env => (first_then.mp (ran env)).1⟩,
      (fun bad => by cases bad),fun c mem => ready c (.tail _ mem),
      fun env => (first_then.mp (ran env)).2⟩
  · rintro ⟨first,_,others,tail⟩
    obtain ⟨avail,head⟩ := proved_iff.mpr first
    refine ⟨(fun bad => by cases bad),?_,fun env => first_then.mpr ⟨head env,tail env⟩⟩
    intro c mem
    cases mem with
    | head => exact avail
    | tail _ m => exact others _ m

theorem queries_iff : Batch col a host cs ↔ Queries col a host cs := by
  constructor
  · intro ran
    cases host with
    | false =>
      induction cs with
      | nil => exact .done
      | cons x xs ih =>
        obtain ⟨ok,rest⟩ := keep_iff.mp ran
        exact .keep ok (ih rest)
    | true =>
      obtain ⟨size,avail,all⟩ := ran
      have count := size rfl
      cases cs with
      | nil => cases count
      | cons x xs =>
        cases xs with
        | nil => exact .release (proved_iff.mp ⟨avail x (.head _),fun env => (first_then.mp (all env)).1⟩)
        | cons => cases count
  · intro good
    induction good with
    | done => exact ⟨(fun bad => by cases bad),(fun _ mem => nomatch mem),fun _ => Flow.VM.execution_iff.mpr .done⟩
    | keep first _ ih => exact keep_iff.mpr ⟨first,ih⟩
    | release first =>
      obtain ⟨ready,run⟩ := proved_iff.mpr first
      refine ⟨fun _ => rfl,?_,fun env => first_then.mpr ⟨run env,Flow.VM.execution_iff.mpr .done⟩⟩
      intro c mem
      cases mem with
      | head => exact ready
      | tail _ bad => cases bad

end JsProof.Test262.TypedSearchComposition

import JModelArrayChanges
import JModelArrayCopyTrace
import Test262ArrayBorrow

/-!
Borrowed methods use the actual primitive or boxed receiver. Method
resolution and construction of the receiver remain separate. Prototype
writes and deletions change the input to every subsequent lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ArrayBorrowed
open Test262 Test262.ArrayBorrow
open GeneratorMeta (key flag)
open IteratorCells (Memory)
open IteratorCells.Id (arrayProto)
open ArrayPrepare (callId rangeProto freshError)
open ArrayThis (methodId)
open ArrayCopy (boolProto)
variable {h t : Memory} {helper : Bool}

theorem chain {α : Type} {old step : Memory → α → Memory → Prop} {xs : List α}
    (same : ∀ {s a t}, step s a t ↔ old s a t) :
    Ran old h xs t ↔ Series.Path step h xs t := by
  refine Series.by_steps ?_ ?_
  · intros; constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .endOf
  · intros; constructor
    · intro ok; cases ok with
      | step head tail => exact ⟨_,same.mpr head,tail⟩
    · exact fun ⟨_,head,tail⟩ => .step (same.mp head) tail

def End (h : Memory) (c : Edit) (t : Memory) :=
  Objects.Get IteratorCells.invoke h arrayProto (key (name c.method)) (.object arrayProto)
    h.nodes.length (.normal (.object (slot c.method)),h) ∧
  Objects.Get IteratorCells.invoke h (slot c.method) (key "call") (.object (slot c.method))
    h.nodes.length (.normal (.object callId),h) ∧
  t.extra.bad = false ∧ ∃ n,
    ArrayActions.Rejected ops.edit (c.receiver.make h).2 (c.request h) n t

theorem end_iff {c} : End h c t ↔ Edited h c t :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => ArrayActions.rejected_iff

def Sorting (h : Memory) (c : ArrayBorrow.Order) (t : Memory) :=
  let (i,g) := ArrayBorrow.lookup h
  Objects.Get IteratorCells.invoke g i (key "sort") (.object i) g.nodes.length
    (.normal (.object methodId),g) ∧
  Objects.Get IteratorCells.invoke g methodId (key "call") (.object methodId)
    g.nodes.length (.normal (.object callId),g) ∧
  ∃ status cap, RangeWalk.Sorting sortOps g (c.request g) cap (status,t) ∧ Matched g c (status,t)

theorem sort_iff {c} : Sorting h c t ↔ Sorted h c t := by
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => ?_
  constructor
  · rintro ⟨_,run,seen⟩
    obtain ⟨n,exec,_⟩ := RangeWalk.sort_iff.mp run
    exact ⟨n,exec,seen⟩
  · exact fun ⟨n,exec,seen⟩ => ⟨n,RangeWalk.sort_iff.mpr ⟨n,exec,Nat.le_refl _⟩,seen⟩

def Mutate (f : Flow.Effect.Step Memory (Objects.Completion Bool)) (h t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (.action f "prototype mutation") h)
    (Flow.VM.start (.done (.normal true)) t)

theorem mutate_iff {f} : Mutate f h t ↔ f h = some (.normal true,t) := by
  rw [Mutate,Flow.Linear.trace_iff,Flow.Linear.action]

def Operation (h : Memory) (a : ArrayBorrow.Action) (t : Memory) : Prop :=
  match a with
  | .write k d =>
    Mutate (fun u => Objects.set IteratorCells.invoke u boolProto k.key (.primitive d)
      (.object boolProto) u.nodes.length) h t
  | .delete k => Mutate (fun u => Objects.Deletion.remove u boolProto k.key) h t
  | .copy b c (some want) =>
    ArrayCopy.resolved c.method h = true ∧ ∃ i,
      CopyTrace.Output ops h c (flag b) i t ∧ CopyTrace.Checked t i want
  | .copy b c none =>
    ArrayCopy.resolved c.method h = true ∧ ∃ e,
      CopyTrace.Invoke ops h c.method (flag b) c.values (.throwValue e,t) ∧
      t.extra.bad = false ∧ freshError t e rangeProto = true

theorem operation_iff {a} : Operation h a t ↔ Effect h a t := by
  cases a with
  | write => exact mutate_iff.trans Objects.set_iff.symm
  | delete => exact mutate_iff.trans Objects.Deletion.remove_iff
  | copy _ _ want =>
    cases want with
    | some => exact and_congr_right fun _ => exists_congr fun _ =>
        and_congr CopyTrace.output_iff CopyTrace.checked_iff
    | none => exact and_congr_right fun _ => exists_congr fun _ =>
        and_congr CopyTrace.invoke_iff Iff.rfl

def Seen (helper : Bool) : ArrayBorrow.Program → Prop
  | .ends xs => helper = false ∧ xs ≠ [] ∧ ∃ t, Series.Path End ends xs t
  | .sort xs => helper = false ∧ xs ≠ [] ∧ ∃ t, Series.Path Sorting sorting xs t
  | .booleans xs => helper = true ∧ xs.any compared = true ∧ ∃ t, Series.Path Operation blank xs t

theorem seen_iff {p} : Seen helper p ↔ Passed helper p := by
  cases p with
  | ends => exact and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => (chain end_iff).symm
  | sort => exact and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => (chain sort_iff).symm
  | booleans => exact and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => (chain operation_iff).symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (Seen helper) :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.ArrayBorrowed

import Test262TypedRelativeRead

/-!
Compact tests evaluate each argument in the Array.at coercion realm.
Replace only the length and indexed reads by the actual typed witness.
The conversion state is threaded across successive calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)
open IteratorCells (Elements State Memory)
open ArrayAt (Argument Hook)
open TypedArrays.Relative (readAt CheckedAt)
open TypedColumn (normalize image Built ready)

open ArrayRange (index)
open ArrayAt (convert observed)
open TypedArrays.Relative (read_iff)
open TypedRange (Indexed)

def Want.answer (floating : Bool) : Want → Objects.Completion V
  | .known x => .normal (.primitive x)
  | .filler => .normal (.primitive (.number (if floating then .nan else .posZero)))
  | .error => .typeError

def read (xs : Column) (x : ArraySearch.Offset) (h : Memory) : Option (Outcome State V) := do
  let some i := index xs.length x | return (.normal .undef,h)
  return (.normal (.primitive (← atIndex xs i)),h)

def one (hook : Option Hook) (xs : Column) (floating : Bool)
    (h : Memory) (q : Query) : Option Memory := do
  let (value,t) ← Outcome.after (convert hook h q.arg.raw) (read xs)
  guard (decide (value = q.want.answer floating))
  return t

def ops (a : Snapshot) (hook : Option Hook) : ArraySearch.Ops State :=
  {TypedSearch.indexed a IteratorCells.invoke 2 with convert:=convert hook}

def Actual (hook : Option Hook) (a : Snapshot) (floating : Bool)
    (h : Memory) (q : Query) (t : Memory) :=
  CheckedAt (ops a hook) a.record.length h a.record.id q.arg.raw (q.want.answer floating,t)

variable {xs : Column} {hook : Option Hook} {floating : Bool} {h t : Memory}
  {a : Snapshot} {q : Query} {out : Outcome State V}

theorem read_matches (cells : Indexed a.record a.little a.bytes xs) (x : ArraySearch.Offset) :
    read xs x h = ArrayRange.At.lookup (ops a hook) h a.record.id xs.length x := by
  unfold ArrayRange.At.lookup read
  cases hit : index xs.length x with
  | none => rfl
  | some i =>
    obtain ⟨v,slot⟩ := TypedArrayIndex.in_range.mpr (ArrayRange.index_lt hit)
    dsimp only
    rw [slot]
    exact (cells i v slot _ IteratorCells.invoke h 2).symm

theorem calls_iff (cells : Indexed a.record a.little a.bytes xs)
    (size : a.record.length = some xs.length) :
    Outcome.after (convert hook h q.arg.raw) (read xs) = some out ↔
      CheckedAt (ops a hook) a.record.length h a.record.id q.arg.raw out := by
  rw [size]
  exact Outcome.then_iff (fun x t => by
    rw [read_matches (a:=a) (hook:=hook) cells x]
    exact ArrayRange.At.lookup_iff)

theorem one_iff (cells : Indexed a.record a.little a.bytes xs)
    (size : a.record.length = some xs.length) :
    one hook xs floating h q = some t ↔ Actual hook a floating h q t := by
  rw [Actual,← calls_iff cells size]
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,step,rest⟩ := unpack ok
    obtain ⟨_,eq,last⟩ := unpack rest
    cases last
    cases of_decide_eq_true (guarded eq)
    exact step
  · intro ok
    exact repack ok (repack (GeneratorMeta.entrust (decide_eq_true rfl)) rfl)

def Batch.start (b : Batch) := ArrayAt.start b.items b.hook

def Batch.test (b : Batch) (xs : Column) (floating : Bool) :=
  match ArrayIncludes.run (one b.hook xs floating) b.start b.tests with
  | none => false
  | some t => observed t b.count

def Execution (b : Batch) (a : Snapshot) (floating : Bool) :=
  ∃ t, ArrayIncludes.Sequence (Actual b.hook a floating) b.start b.tests t ∧ observed t b.count = true

theorem executed {b : Batch} (cells : Indexed a.record a.little a.bytes xs)
    (size : a.record.length = some xs.length) (ok : b.test xs floating = true) :
    Execution b a floating := by
  unfold Batch.test at ok
  cases eq : ArrayIncludes.run (one b.hook xs floating) b.start b.tests with
  | none => rw [eq] at ok;cases ok
  | some t =>
    rw [eq] at ok
    exact ⟨t,(ArrayIncludes.sequence_iff (step:=Actual b.hook a floating)
      (one_iff cells size)).mp eq,ok⟩
end JsProof.Test262.TypedRelative

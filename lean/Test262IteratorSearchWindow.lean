import Test262IteratorSearchConversion

/-!
Each call captures the unmodified length. The first argument is
absent or numeric. In the second call valueOf resizes the underlying
buffer after this length has been read. The old window is used with
the new memory phase, including when the offset is negative.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

def Case.ready (c : Case) :=
  decide (0 < c.size ∧ c.size ≤ 8 ∧ c.change.size ≤ 8) &&
    Mutation.valid (IteratorStable.empty c.size) (.fill c.write)

structure Ready (c : Case) : Prop where
  live : 0 < c.size
  small : c.size ≤ 8
  fits : c.change.size ≤ 8
  write : Mutation.valid (IteratorStable.empty c.size) (.fill c.write) = true

theorem ready_iff (c : Case) : c.ready = true ↔ Ready c := by
  rw [Case.ready,Bool.and_eq_true,decide_eq_true_iff]
  exact ⟨fun ⟨⟨a,b,d⟩,w⟩ => ⟨a,b,d,w⟩,fun r => ⟨⟨r.live,r.small,r.fits⟩,r.write⟩⟩

def Case.assertion (c : Case) (last : Bool) := if last then c.last else c.first

def Case.position (c : Case) (last : Bool) :=
  if last then some c.change.value else c.fromIndex

def Case.request (c : Case) (big last : Bool) : Request :=
  let a := c.assertion last
  ⟨a.method,.object owner,(a.needle.map (emitted big)).getD .undef,
    if last then some (.object argument) else c.fromIndex.map (fun n => .primitive (.number n))⟩

def entry (last : Bool) := if last then update start else start

def Case.window (c : Case) (last : Bool) :=
  ArraySearch.window (c.assertion last).method c.size ((c.position last).map ArraySearch.truncate)

def Case.selection (c : Case) (big last : Bool) : Query State :=
  ArraySearch.requestQuery (c.ops big) (c.request big last) owner c.size
    ((c.position last).map ArraySearch.truncate)

theorem size_preserved (r : Rule) (i n : Nat) (s : Buffer) :
    (r.write i n s).size = s.size := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [Rule.write,ih]
    rfl

theorem Case.size_preserved (c : Case) : c.buffer.size = c.size :=
  IteratorSearch.size_preserved ..

theorem Case.length (c : Case) : cells c.region c.buffer = c.size := by
  rw [cells,c.size_preserved,Case.region,view]
  cases c.fixed <;> simp only [Region.length,Region.endPos,Bool.false_eq_true,ite_false,
    ite_true,Option.getD_none,Option.getD_some,Nat.zero_add,Nat.sub_zero,Nat.le_refl,Nat.zero_le]

theorem measured (c : Case) (big : Bool) :
    (c.ops big).get start owner lengthKey =
      some (.normal (ArrayFrom.index c.size),start) := by
  change some (Objects.Completion.normal (ArrayFrom.index (cells c.region c.buffer)),start) = _
  rw [c.length]

variable {c : Case}

theorem prepared (ok : Ready c) (big last : Bool) :
    ArraySearch.prepare (c.ops big) start (c.request big last) =
      some (.normal (c.selection big last),entry last) := by
  have room : c.size ≤ ArraySearch.limit := Nat.le_trans ok.small (by decide)
  rw [ArraySearch.captured (i:=owner) rfl (measured c big)
    (numeric c.change start (.ofNat c.size)),ArraySearch.length_nat room,Case.selection]
  cases sz : c.size with
  | zero => exact (Nat.ne_of_gt ok.live sz).elim
  | succ n =>
    cases last with
    | false =>
      rw [Case.request,Case.position]
      cases c.fromIndex <;> rfl
    | true =>
      change (c.change.convert start (.object argument)).map _ = _
      rw [change]
      rfl

theorem captured (c : Case) (big last : Bool) :
    (c.selection big last).window.length = c.size :=
  ArraySearch.window_length ..

theorem growth_keeps_bound (ok : Ready c) (big : Bool) (fuel : Nat) :
    ArraySearch.run (c.ops big) start (c.request big true) fuel =
      (c.selection big true).scan (update start) 0 fuel := by
  rw [ArraySearch.run,prepared ok]
  rfl
end JsProof.Test262.IteratorSearch

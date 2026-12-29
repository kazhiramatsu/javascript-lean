import Test262TypedRABBatchSyntax

/-!
An indexed write goes through the actual key and receiver. The
typed-integer conversion and element codec then act on the common
buffer. All observable cells, including those outside this window,
retain an Image proof after each write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open IteratorResizeCallback (projected in_range concrete atIndex)
open IteratorResizeEdit (memory base put written fromValue)
open Assign (indexKey)

def write (r : Region) (s : Buffer) (i x : Nat) : Option Buffer := do
  guard (decide (i < cells r s ∧ x < 21))
  return setCell s (r.offset+i) x

variable {s t : Buffer} {r : Region} {e : Element} {le : Bool}
  {b d : Block} {i x : Nat}

def ReadAt (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (i x : Nat) :=
  concrete r e le b i = some (.primitive (scalar e x)) ∧
  (base r (format e).big).get (memory s) owner (indexKey i) =
    some (.normal (.primitive (scalar e x)),memory s)

structure Written (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (i x : Nat) (t : Buffer) (d : Block) : Prop where
  valid : i < cells r s
  indexed : put r (format e).big (memory s) owner (indexKey i) (conversion e x) =
    some (.normal (),memory t)
  change : TypedArrays.SetRead (span e s.size) (format e) le (r.offset+i) (conversion e x)
    (.primitive (scalar e x)) b.data d.data
  stored : Image e le t d
  size : t.size = s.size

theorem key_small (image : Image e le s b) (valid : i < cells r s) :
    i < Arrays.maxLength :=
  Nat.lt_of_lt_of_le (in_range valid) (Nat.le_trans image.bound (by decide)) |>
    Nat.lt_of_le_of_lt (Nat.le_add_left i r.offset)

theorem read (image : Image e le s b) (valid : i < cells r s) :
    ReadAt r s e le b i (s.cell (r.offset+i)) := by
  have value : concrete r e le b i = some (.primitive (scalar e (s.cell (r.offset+i)))) := by
    rw [projected image,atIndex,ite_eq_left valid]
    rfl
  refine ⟨value,?_⟩
  rw [IteratorResizeEdit.read (h:=memory s) image (key_small image valid),value]
  rfl

private def fixed : Nat → Bool
  | 0 => true
  | n+1 => decide (ByteConversions.clamp (.ofNat n) = n) && fixed n

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 500000 in
private theorem all_small : fixed 21 = true := by kernel_rfl

private theorem clamped {n : Nat} (ok : fixed n = true) (small : x < n) :
    ByteConversions.clamp (.ofNat x) = x := by
  induction n with
  | zero => cases small
  | succ n ih =>
    obtain ⟨atN,prior⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with rfl | lt
    · exact of_decide_eq_true atN
    · exact ih prior lt

theorem exact_input (e : Element) (small : x < 21) :
    conversion e x = emitted (format e).big x := by
  unfold conversion
  split
  · next eq =>
    cases eq
    rw [ByteConversions.input,ite_eq_left (Eq.refl _),clamped all_small small]
    rfl
  · rfl

theorem written_at (image : Image e le s b) (ok : write r s i x = some t) :
    ∃ d, Written r s e le b i x t d := by
  obtain ⟨_,yes,done⟩ := unpack ok
  obtain ⟨valid,small⟩ := of_decide_eq_true (guarded yes)
  cases done
  obtain ⟨bytes,store,after⟩ := written image (in_range valid) small
  refine ⟨extent e s.size bytes,valid,?_,store,after,rfl⟩
  have origin : fromValue (conversion e x) = some x := by
    rw [exact_input e small]
    cases (format e).big with
    | false => exact Arrays.asLength_natural (Nat.le_trans (Nat.le_of_lt small) (by decide))
    | true => rfl
  have mark : decide (x < 21 ∧ conversion e x = emitted (format e).big x) = true :=
    decide_eq_true ⟨small,exact_input e small⟩
  rw [put,origin]
  dsimp only [guard,ite_eq_left (Eq.refl owner),Option.bind,pure,Pure.pure,Bind.bind]
  rw [mark,Arrays.indexKey_parses (key_small image valid)]
  dsimp only [Option.bind,pure,Pure.pure,Bind.bind,ite_true]
  rw [show decide (i < cells r (memory s).extra) = true from decide_eq_true valid]
  rfl
end JsProof.Test262.TypedRABBatch

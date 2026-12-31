import Test262SmTypedOffsetWrapper

/-!
Byte separation in both directions is a property of actual writes. A marker write frames every later element. Arbitrarily many subsequent writes in the second view preserve the marker for every byte encoding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open TypedColumn (update)
open DataViews (recorded pack_congr)

/-- Element zero of a lies wholly before b or in a different buffer. -/
def Before (a b : Witness) :=
  a.view.buffer ≠ b.view.buffer ∨
    a.view.offset + a.view.element.bytes ≤ b.view.offset

variable {a b : Witness} {le : Bool} {xs ys : Column} {s t : History}

theorem start (a : Witness) (le : Bool) :
    (region a le 0).start = a.view.offset := by
  change a.view.offset + 0 * a.view.element.bytes = a.view.offset
  rw [Nat.zero_mul,Nat.add_zero]

theorem earlier (ok : Before a b) (le : Bool) (i : Nat) :
    (region a le 0).buffer ≠ (region b le i).buffer ∨
    (region a le 0).start + (region a le 0).width ≤ (region b le i).start := by
  rcases ok with other|lower
  · exact .inl other
  · rw [start]
    exact .inr (Nat.le_trans lower (Nat.le_add_right ..))

theorem remote {id : ObjectId} (writes : Writes b le i xs ys s t) (other : id ≠ b.view.buffer)
    (pick : Encoding) (j : Nat) : replay pick t id j = replay pick s id j := by
  induction writes with
  | nil => rfl
  | @cons _ _ n flag _ i _ _ s _ _ _ _ _ ih =>
    exact ih.trans ((recorded pick s (update b le i n flag)).outside id j (.inl other))

theorem front (apart : Before a b) (writes : Writes b le i xs ys s t)
    (pick : Encoding) :
    (region a le 0).read (replay pick t) = (region a le 0).read (replay pick s) := by
  apply pack_congr
  intro j inside
  by_cases same : a.view.buffer = b.view.buffer
  · have low := (earlier apart le i).resolve_left (fun h => h same)
    have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) low
    change replay pick t a.view.buffer _ = replay pick s a.view.buffer _
    rw [same]
    exact writes.earlier pick _ lt
  · exact remote writes same pick _

theorem tail (apart : Before a b)
    (writes : Writes a le 0 [x] [y] s t) (pick : Encoding) (i : Nat) :
    (region b le i).read (replay pick t) = (region b le i).read (replay pick s) := by
  cases writes with
  | @cons _ _ n flag _ _ _ _ _ _ _ _ _ rest =>
    cases rest
    apply pack_congr
    intro j _
    apply (recorded pick s (update a le 0 n flag)).outside
    rcases earlier apart le i with other|low
    · exact .inl (Ne.symm other)
    · exact .inr (.inr (Nat.le_trans low (Nat.le_add_right ..)))

theorem tail_zero (apart : Before a b)
    (writes : Writes a le 0 [x] [y] [] t) (pick : Encoding) (i : Nat) :
    (region b le i).read (replay pick t) = 0 :=
  (tail apart writes pick i).trans (SmTypedDense.zero_read _)

end JsProof.Test262.SmTypedOffset

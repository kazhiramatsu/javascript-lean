import Test262TypedRABSetSourceArray

/-!
A single machine derivation couples the increasing own-index reads
with their exact, interleaved writes to the target byte store. The
length, bound and brand checks precede the first element read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)

namespace Dense

open TypedArrays.Transfer (Context Ops Info End Step typed action choose dispatch)
open TypedArrayIndex (region converted)

variable {w : Witness} {le : Bool} {i n : Nat} {ys xs : Column}
  {h t : Bytes} {x : Option Nat}

theorem read_rows (small : ys.length ≤ 10) (x : Option Nat) (i : Nat)
    (matchRow : ∀ j v, atIndex xs j = some v → atIndex ys (i+j) = some v)
    (exactValues : xs.all (exactCell w.view.element) = true) (le : Bool) (h : Bytes) :
    ∃ t, Runs (context w x) (ops w le) (state ys h) (.read w.id (toIndex x) 0 i xs.length)
        ⟨.result,.normal,state ys t⟩ ∧ Filled w le (toIndex x+i) xs h t := by
  induction xs generalizing i h with
  | nil =>
    exact ⟨h,.next (q:=.stop .result .normal) ⟨rfl,rfl⟩ .stop,.nil⟩
  | cons v tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at exactValues
    obtain ⟨first,remaining⟩ := exactValues
    obtain ⟨word,nan,code,value⟩ := ByteConversions.compare_iff.mp first
    let k := (region w le (toIndex x+i)).write word h
    have agrees : ∀ j v, atIndex tail j = some v → atIndex ys (i+1+j) = some v := by
      intro j z hit
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact matchRow (j+1) z hit
    obtain ⟨t,run,writes⟩ := ih (i+1) agrees remaining k
    obtain ⟨read,put⟩ := TypedArrays.Transfer.interleaved
      (ctx:=context w x) (ops:=ops w le) (n:=tail.length) (m:=toIndex x) (i:=i)
      (got _ h small (matchRow 0 v rfl)) (saved code)
    rw [← Nat.add_assoc] at writes
    exact ⟨t,.next read (.next put run),.cons code value ((region w le _).stores word h) writes⟩

theorem route (apart : w.id ≠ 0) (live : w.length = some n) (shiftOK : toIndex x ≤ 10)
    (small : ys.length ≤ 10) {out : End Bytes}
    (run : Runs (context w x) (ops w le) (state ys h)
      (choose w.id ⟨n,big w.view.element⟩ (some (toIndex x)) (.ordinary 0) ys.length) out) :
    Runs (context w x) (ops w le) (state ys h) .start out := by
  let info : Info := ⟨n,big w.view.element⟩
  let atPos := some (toIndex x)
  apply offset_normal (target w le x) (shift w le x ys h)
  rw [index shiftOK]
  refine .next (target_live (size live le ys h)) ?_
  have plain : typed (ops w le).has (context w x).source = none := by
    change (if decide (0 = w.id) then some 0 else none) = _
    rw [decide_eq_false (Ne.symm apart)];rfl
  refine .next (q:=.getLength w.id info atPos 0) (t:=state ys h) ?_ ?_
  · rw [TypedArrays.Transfer.Step,action,dispatch,plain]
    exact ⟨.normal 0,rfl,rfl⟩
  refine .next (q:=.length w.id info atPos 0 (.primitive (.number (.ofNat ys.length))))
    (t:=state ys h) ⟨.normal _,read_length _ _ _,rfl⟩ ?_
  refine .next (q:=.range w.id info atPos (.ordinary 0) ys.length)
    (t:=state ys h) ⟨.normal (.ofNat ys.length),rfl,?_⟩ (.next ⟨rfl,rfl⟩ run)
  change _ = TypedArrays.Transfer.Frame.range _ _ _ _
    (ArraySearch.toLength (ArraySearch.truncate (.ofNat ys.length)))
  rw [ArraySearch.length_nat (Nat.le_trans small (by decide))]

structure Done (w : Witness) (le : Bool) (x : Option Nat) (ys : Column) (h t : Bytes) : Prop where
  dense : Arrays.literal none (slots ys) = some (object ys)
  trace : Runs (context w x) (ops w le) (state ys h) .start ⟨.result,.normal,state ys t⟩
  writes : Filled w le (toIndex x) ys h t

theorem done (apart : w.id ≠ 0) (live : w.length = some n) (bound : n ≤ 10)
    (room : toIndex x+ys.length ≤ n)
    (exactValues : ys.all (exactCell w.view.element) = true) (le : Bool) (h : Bytes) :
    ∃ t, Done w le x ys h t := by
  have small := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans room bound)
  have shiftOK := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans room bound)
  obtain ⟨t,run,writes⟩ := read_rows small x 0
    (fun j v hit => by rw [Nat.zero_add];exact hit) exactValues le h
  refine ⟨t,literal small,route apart live shiftOK small ?_,writes⟩
  rw [choose,ite_eq_right (Nat.not_lt_of_le (Nat.add_comm _ _ ▸ room))]
  exact run

theorem Done.retained (did : Done w le x ys h t)
    (before : Contents w le h xs) :
    Contents w le t (TypedSetCopy.overlay xs ys (toIndex x)) := by
  intro j v hit
  rcases TypedSetCopy.overlay_hit hit with ⟨k,rfl,found⟩ | ⟨away,found⟩
  · exact did.writes.read found
  cases away with
  | inl low => exact (TypedSetTables.stored_before did.writes low).trans (before _ _ found)
  | inr high => exact (TypedSetTables.stored_after did.writes high).trans (before _ _ found)

theorem Done.other (did : Done w le x ys h t) {id : Nat} (apart : id ≠ w.view.buffer)
    (i : Nat) : t id i = h id i :=
  TypedSetTables.untouched did.writes apart i

end Dense
end JsProof.Test262.TypedRABSetSource

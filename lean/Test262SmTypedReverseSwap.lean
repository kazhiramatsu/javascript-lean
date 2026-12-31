import Test262SmTypedReverseShell
import Test262SmTypedWalkTrace
import Test262HarnessDeepPlan
import ObjectTypedOwnKeys

/-!
Starting from the exact shell copy, read both indices before either write, preserve receiver identity and perform precisely two stores per pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReverse
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs source)
open SmTypedShell (order)
open TypedColumn (Normalized Converts)
open DataViews (Update History Encoding Admits replay)
open TypedReverse (row)
open TypedSwaps (Cells)

open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot result approve)
open TypedArrays.Mirror (window upper)

theorem before_end {xs : Column} (x : Datum) (lt : i < xs.length) :
    atIndex (xs ++ [x]) i = atIndex xs i := by
  induction xs generalizing i with
  | nil => cases lt
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem end_at (xs : Column) (x : Datum) : atIndex (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem reflected {xs : Column} (lt : i < xs.length) :
    atIndex xs.reverse i = atIndex xs (upper xs.length i) := by
  induction xs with
  | nil => cases lt
  | cons x xs ih =>
    rw [List.reverse_cons,List.length_cons] at *
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|lower
    · subst i
      rw [← List.length_reverse (as:=xs)] at * -- restore the final index
      rw [end_at,upper,Nat.sub_self]
      rfl
    · rw [before_end x (by rw [List.length_reverse];exact lower),ih lower,upper,upper,
        Nat.succ_sub lower]
      rfl

theorem finished {xs : Column} (done : TypedSwaps.Complete w le xs.length xs.length (row xs) s t out) :
    Cells w le xs.reverse.length (row xs.reverse) t := by
  rw [List.length_reverse]
  apply done.finished.transport
  intro i lt
  rw [TypedArrays.Mirror.reflected _ lt,row,row,reflected lt]

structure Exchange (c : Ctor) (a : Arg) (le : Bool) (s t : History) : Prop where
  taken : TypedSwaps.Complete (slot c a) le (a.column c.element).length
    (a.column c.element).length (row (a.column c.element)) s t target
  after : Cells (slot c a) le (a.mirror.column c.element).length (row (a.mirror.column c.element)) t
  count : t.length = s.length + 2 * ((a.column c.element).length / 2)

theorem swap (view : ReadyView c a) (start : Born c a le before s) :
    ∃ t, Exchange c a le s t := by
  have names : TypedSwaps.Named (a.column c.element).length :=
    fun _ lt => TypedSearch.key_proof (Nat.lt_of_lt_of_le lt view.short)
  obtain ⟨t,done⟩ := TypedSwaps.execute (Nat.le_refl _) view.length names start.finalCells
  refine ⟨t,done,?_,?_⟩
  · rw [Arg.rev_column];exact finished done
  · have count := done.run.count
    rw [Nat.mul_zero,Nat.add_zero] at count
    exact count

end JsProof.Test262.SmTypedReverse

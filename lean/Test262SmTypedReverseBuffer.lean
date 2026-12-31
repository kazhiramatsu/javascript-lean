import Test262SmTypedReverseInput

/-!
Tie typed construction and the shell copy to actual byte histories. Direct lengths begin with an empty log. Literal inputs are converted element by element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedMapped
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

open TypedColumn (Writes)
open TypedArrayIndex (Filled region)

theorem stable_cell {i x} (fit : ValuesFit w.view.element xs)
    (hit : atIndex xs i = some x) : TypedSwaps.stable w x := by
  obtain ⟨y,same,conv⟩ := fit.normalized.nth hit
  rw [hit] at same
  cases same
  exact TypedColumn.lane_iff.mpr conv

theorem cells {w : Witness} (fit : ValuesFit w.view.element xs)
    (prior : ∀ u ∈ s, DataViews.Update.Valid u)
    (reads : ∀ pick, Admits pick s → Holds w le (replay pick s) 0 xs) :
    Cells w le xs.length (row xs) s := by
  refine ⟨prior,?_,?_⟩
  · intro i hi
    obtain ⟨x,hit⟩ := TypedArrayIndex.in_range.mpr hi
    rw [row,hit]
    exact stable_cell fit hit
  · intro pick valid i hi
    obtain ⟨x,hit⟩ := TypedArrayIndex.in_range.mpr hi
    have v := reads pick valid i x hit
    rw [Nat.zero_add] at v
    rw [row,hit]
    exact v

theorem reads {w : Witness} {xs : Column}
    (src : Cells w le xs.length (row xs) s) (valid : Admits pick s) :
    Holds w le (replay pick s) 0 xs := by
  intro i x hit
  have v := src.read pick valid i (SmTypedClone.within hit)
  rw [row,hit] at v
  rw [Nat.zero_add]
  exact v

theorem copies {xs : Column} (step : Writes w le i xs xs s t)
    (fit : ValuesFit w.view.element xs) :
    Filled w le i xs (replay Update.word s) (replay Update.word t) := by
  induction xs generalizing i s with
  | nil => cases step; exact .nil
  | cons x xs ih =>
    cases step with
    | cons scalar encode decode later =>
      rw [fit.scalar x (.head _)] at scalar
      cases scalar
      have valid : ValuesFit w.view.element xs := SmTypedClone.cells_iff.mp
        (Bool.and_eq_true_iff.mp (SmTypedClone.cells_iff.mpr fit)).2
      exact .cons encode decode ((region w le i).stores _ _) (ih later valid)

inductive Began (c : Ctor) (le : Bool) : Arg → History → Prop where
  | empty : SmTypedSet.Built c.element 0 → Began c le .empty []
  | direct : SmTypedSet.Built c.element n → Began c le (.direct n) []
  | literal : SmTypedInput.Prepared c.element xs (xs.map (converted c.element)) →
      TypedColumn.Built false xs (xs.map (converted c.element)) c.element .passthrough le s →
      Began c le (.list xs) s

def base (c : Ctor) (a : Arg) := record c.element a.raw
def result (c : Ctor) (a : Arg) := finishAs c a.raw.length donorTag (base c a)

def AtStart (c : Ctor) (a : Arg) (le : Bool) (s : History) :=
  Cells (base c a) le (a.column c.element).length (row (a.column c.element)) s

theorem start (mem : c ∈ roster .any) (ok : Permitted a) (le : Bool) :
    ∃ s, Began c le a s ∧ AtStart c a le s := by
  have data := ok.prepared mem
  have limit := Nat.le_trans ok.short (show 10 ≤ 4096 by decide)
  cases a with
  | empty =>
    exact ⟨[],.empty (SmTypedSet.built _ limit),cells data.2
      (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)⟩
  | direct n =>
    have conv := SmTypedDense.numeric _ (numeric mem).2
    have same : (Arg.direct n).column c.element = blank n := by
      have h := TypedColumn.normalize_iff.mpr (collapse ok.numbers (numeric mem).1).1
      have g := TypedColumn.normalize_iff.mpr (SmTypedDense.normal (n:=n) conv)
      exact Option.some.inj (h.symm.trans g)
    rw [Arg.raw,SmTypedDense.size] at limit
    refine ⟨[],.direct (SmTypedSet.built _ limit),cells data.2
      (fun _ h => by cases h) ?_⟩
    intro pick valid i x hit
    rw [same] at hit
    rw [SmTypedDense.found hit,TypedCtorCopy.readAt,DataViews.replay,SmTypedDense.zero_read]
    exact conv.decode
  | list xs =>
    obtain ⟨s,built⟩ := data.1.writes le
    refine ⟨s,.literal data.1 built,cells data.2 (built.writes.valid fun _ h => by cases h) ?_⟩
    intro pick valid i x hit
    rw [Nat.zero_add]
    exact built.read valid hit

end JsProof.Test262.SmTypedMapped

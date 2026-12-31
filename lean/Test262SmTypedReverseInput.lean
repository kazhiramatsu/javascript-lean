import Test262SmTypedIncludesPoison
import Test262TypedReversePaint
import Test262SmTypedAcrossBytes
import Test262Decimal

/-!
A shell argument retains the raw input and its per-element conversion. Fractions are normalized before comparing two views. Direct lengths allocate blank storage.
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

inductive Arg where
  | empty
  | direct (length : Nat)
  | list (xs : Column)
  deriving Lean.ToExpr, DecidableEq

def Arg.raw : Arg → Column
  | .empty => []
  | .direct n => blank n
  | .list xs => xs

def Arg.mirror : Arg → Arg
  | .empty => .empty
  | .direct n => .direct n
  | .list xs => .list xs.reverse

theorem Arg.reflected (a : Arg) : a.mirror.raw = a.raw.reverse := by
  cases a with
  | empty | list => rfl
  | direct n => exact (List.reverse_replicate ..).symm

def converted (e : Element) (d : Datum) := (TypedColumn.lane e d).getD .undef

def accepted (d : Datum) :=
  order.all fun e =>
    let y := converted e d
    decide (TypedColumn.lane e d = some y) && SmTypedClone.cell e y

def Stable (d : Datum) :=
  ∀ e ∈ order, Converts e d (converted e d) ∧ ValuesFit e [converted e d]

theorem accepted_iff {d} : accepted d = true ↔ Stable d := by
  rw [accepted,Values.checked_all]
  constructor
  · intro h e mem
    have ok := Bool.and_eq_true_iff.mp (h e mem)
    exact ⟨TypedColumn.lane_iff.mp (of_decide_eq_true ok.1),
      SmTypedClone.cells_iff.mp (Bool.and_eq_true_iff.mpr ⟨ok.2,rfl⟩)⟩
  · intro h e mem
    have ok := h e mem
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (TypedColumn.lane_iff.mpr ok.1),
      (Bool.and_eq_true_iff.mp (SmTypedClone.cells_iff.mpr ok.2)).1⟩

theorem collapse {xs : Column} (all : ∀ x ∈ xs, Stable x) (mem : e ∈ order) :
    Normalized e xs (xs.map (converted e)) ∧ ValuesFit e (xs.map (converted e)) := by
  induction xs with
  | nil => exact ⟨.nil,SmTypedClone.cells_iff.mp rfl⟩
  | cons x xs ih =>
    have one := all x (.head _) e mem
    have more := ih (fun d hd => all d (.tail _ hd))
    exact ⟨.cons one.1 more.1,SmTypedClone.cells_iff.mp
      (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp
       (SmTypedClone.cells_iff.mpr one.2)).1,SmTypedClone.cells_iff.mpr more.2⟩)⟩

def Arg.column (a : Arg) (e : Element) := a.raw.map (converted e)

theorem Arg.length (a : Arg) (e : Element) : (a.column e).length = a.raw.length :=
  List.length_map _

theorem Arg.rev_column (a : Arg) (e : Element) :
    a.mirror.column e = (a.column e).reverse := by
  rw [Arg.column,Arg.reflected,Arg.column,List.map_reverse]

def allowed (a : Arg) := decide (a.raw.length ≤ 10) && SmTypedOffset.widths a.raw.length &&
  (SmTypedLoop.drain (a.raw.map Value.primitive)).isSome && a.raw.all accepted

structure Permitted (a : Arg) : Prop where
  short : a.raw.length ≤ 10
  geometry : ∀ e, Fits e a.raw.length
  array : SmTypedLoop.Literal (a.raw.map Value.primitive)
  numbers : ∀ d ∈ a.raw, Stable d

theorem allowed_iff {a} : allowed a = true ↔ Permitted a := by
  rw [allowed,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    SmTypedOffset.widths_iff,Values.checked_all]
  have lit : (SmTypedLoop.drain (a.raw.map Value.primitive)).isSome = true ↔
      SmTypedLoop.Literal (a.raw.map Value.primitive) := by
    rw [← SmTypedLoop.drain_iff]
    cases SmTypedLoop.drain (a.raw.map Value.primitive) with
    | none => decide
    | some v => cases v; exact ⟨fun _ => rfl,fun _ => rfl⟩
  rw [lit]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,fun x hx => accepted_iff.mp (h.2 x hx)⟩,
    fun h => ⟨⟨⟨h.short,h.geometry⟩,h.array⟩,fun x hx => accepted_iff.mpr (h.numbers x hx)⟩⟩

theorem Permitted.prepared (ok : Permitted a) (mem : c ∈ roster .any) :
    SmTypedInput.Prepared c.element a.raw (a.column c.element) ∧
      ValuesFit c.element (a.column c.element) := by
  have elems := collapse ok.numbers (numeric mem).1
  have limit := Nat.le_trans ok.short (show 10 ≤ 4096 by decide)
  have legal : TypedColumn.ready false a.raw c.element = true := by
    change ((decide (a.raw.length ≤ 4096) && true) && decide (a.raw.length ≤ 4096)) = true
    rw [decide_eq_true limit]; rfl
  have list := ok.array
  unfold SmTypedLoop.Literal at list
  rw [List.length_map] at list
  refine ⟨⟨list,legal,fun le => ?_⟩,elems.2⟩
  exact TypedColumn.built (flags:=⟨false,false,false⟩) legal
    (TypedColumn.normalize_iff.mpr elems.1) (fun _ => rfl) (.head _) le

end JsProof.Test262.SmTypedMapped

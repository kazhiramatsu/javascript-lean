import Test262TypedRABSpanEffect

/-!
An explicit end pins the result size, including when that end came from
a .length getter. Rejecting a range requires actual failure in
InitializeTypedArrayFromArrayBuffer. A failing guard only leaves a case
unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open IteratorResize (written Fill)
open TypedRABWindow (sub output target Choice Construct Equal)
open TypedArrays.Region (Constructed Fault)
open TypedSpecies (resultId)
open TypedRABCallback (choose)

open TypedRABWindow (nativeArguments arguments aliases issued outside shares input)

def accept (r : Region) (a : Span) (s : Buffer) (big : Bool) : Option (List Datum) → Bool
  | none => decide ((sub r a).length s.size = none)
  | some xs => decide ((sub r a).length s.size = some a.count) &&
      decide (a.count = xs.length) && TypedRABWindow.equal s big (r.offset+a.first) xs

def Observed (r : Region) (a : Span) (e : Element) (le : Bool) (b : Block) :
    Option (List Datum) → Prop
  | none =>
    let t := sub r a
    (∀ derived, Choice derived) ∧ a.arguments (r.view e) .subarray = arguments t e ∧
    ∃ why : Fault, why.error = .rangeError ∧
      Constructed (input t e b) resultId () (.error why,())
  | some xs =>
    Construct r a e b .subarray ∧ Equal (output r a e b .subarray) le xs

theorem observed {s : Buffer} {r : Region} {a : Span} {e : Element} {le : Bool}
    {b : Block} {q : Option (List Datum)} (image : Image e le s b)
    (ok : accept r a s (format e).big q = true) : Observed r a e le b q := by
  cases q with
  | none => exact ⟨choose,nativeArguments _ _ _,outside image (of_decide_eq_true ok)⟩
  | some xs =>
    obtain ⟨pair,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨live,size⟩ := Bool.and_eq_true_iff.mp pair
    have count := of_decide_eq_true size
    have fits := of_decide_eq_true live
    have len : (output r a e b .subarray).witness.length = some a.count :=
      (IteratorResize.measured image).trans fits
    exact ⟨⟨nativeArguments _ _ _,issued image fits,aliases _ _ _ _,
      fun d => ⟨choose d,shares image fits d⟩,rfl,rfl⟩,
      len.trans (congrArg some count),
      TypedRABWindow.compared image len ((Nat.zero_add _).trans count.symm) all⟩

def Piece.view (p : Piece) : Region := ⟨0,p.fixed⟩
def Piece.entry (p : Piece) : Buffer :=
  match p.prior with
  | none => written 4
  | some n => (written 4).after n

def Piece.span (p : Piece) := cut .subarray p.fixed (cells p.view p.entry) p.edit p.args

def Piece.check (p : Piece) : Bool :=
  decide (p.view.endPos ≤ 4 ∧ p.prior.getD 4 ≤ 8 ∧ p.edit.size ≤ 8) &&
    accept p.view p.span (p.entry.after p.edit.size) false p.want &&
    accept p.view p.span (p.entry.after p.edit.size) true p.want

theorem accepts {p : Piece} (ok : p.check = true) (big : Bool) :
    accept p.view p.span (p.entry.after p.edit.size) big p.want = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases big
  · exact (Bool.and_eq_true_iff.mp a).2
  · exact b
end JsProof.Test262.TypedRABSpan

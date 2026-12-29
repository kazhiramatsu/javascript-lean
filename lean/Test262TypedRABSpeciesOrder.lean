import Test262TypedRABSpeciesMachine
import Test262TypedRABSpeciesSyntax
import Test262TypedRABSliceObserve

/-!
Intrinsic arguments are evaluated against the old view. The new
constructor has the original allocation count even if its callback
invalidates the source. Refresh uses the callback's actual resulting
capacity after selection of the subclass species.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed Witness SetRead)
open TypedArrays.Window (Prepared Request Span FreshCopy Refreshed Invoked)
open TypedArrays.Transfer (lane)
open DataViews (Bytes zeros pack pack_congr)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Region Image Buffer extent)
open IteratorResizeCallback (cells normalize emitted)
open TypedRABWindow (Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpecies (resultId outputBuffer)
open TypedRABCallback (source)
open TypedRABSlice (output)

open TypedArrays.Species (Produced)
open TypedRABSlice (current)
open TypedSpecies (selection)

open TypedRABSlice (accepts recheck verdict)
open TypedRABWindow (ops initial)
open IteratorStable (Rule Writes empty)

def Args.request : Args → Request
  | .full => ⟨.slice,.undef,.undef⟩
  | .pair x y => ⟨.slice,.primitive (.number x),.primitive (.number y)⟩

def Args.span (n : Nat) : Args → Span
  | .full => ⟨0,n,false⟩
  | .pair x y => ⟨ArrayEdit.relative n (ArraySearch.truncate x),
    ArrayEdit.relative n (ArraySearch.truncate y),false⟩

theorem prepared {w : Witness} {n : Nat} (size : w.length = some n) (a : Args) :
    Prepared ops w a.request initial (.normal (a.span n),initial) := by
  refine .convert (TypedArrays.Window.ordinary_length _ size)
    (TypedArrays.Window.converted_iff.mp ?_)
  cases a with
  | full =>
    have zero : ArrayEdit.relative n (ArraySearch.truncate .nan) = 0 := Nat.min_zero _
    change some (Objects.Completion.normal
      (Span.mk (ArrayEdit.relative n (ArraySearch.truncate .nan)) n false),initial) = _
    rw [zero]
    rfl
  | pair => rfl

def Invokes (r : Region) (a : Span) (e : Element) (b t : Block) (d : Bool) (n : Option Nat) :=
  Invoked (factory e a.count b.size t.size) (current r e b) a (family d)
    (verdict r a e t n,completed d)

theorem invoked {s : Buffer} {e : Element} {le : Bool} {t : Block}
    (image : Image e le s t) (r : Region) (a : Span) (b : Block) (d : Bool) :
    Invokes r a e b t d (recheck r a s) :=
  .normal (created r e b t _ d) ⟨TypedRABSlice.reloaded image r a b d,rfl⟩

def Observed (r : Region) (a : Span) (e : Element) (le : Bool) (b t : Block) :
    Option (List Datum) → Prop
  | none => ∀ d, Invoked (factory e a.count b.size t.size) (current r e b) a (family d)
      (.typeError,completed d)
  | some xs => ∃ n, (∀ d, Invokes r a e b t d (some n)) ∧
      FreshCopy (r.record e t) (fresh e a.count) a n t.data (output r a n e t).data ∧
      Equal (output r a n e t) le xs

theorem observed {r : Region} {a : Span} {s : Buffer} {e : Element} {le : Bool}
    {t : Block} {xs : Option (List Datum)} (image : Image e le s t)
    (ok : accepts r a s (format e).big xs = true) (b : Block) :
    Observed r a e le b t xs := by
  unfold accepts at ok
  cases size : recheck r a s with
  | none =>
    rw [size] at ok
    cases xs with
    | some => cases ok
    | none =>
      intro d
      have step := invoked image r a b d
      rw [size] at step
      exact step
  | some n =>
    rw [size] at ok
    cases xs with
    | none => cases ok
    | some xs =>
      obtain ⟨bound,values⟩ := Bool.and_eq_true_iff.mp ok
      have length := of_decide_eq_true bound
      refine ⟨n,?_,TypedRABSlice.copy _ _ _ _ _,?_,?_⟩
      · intro d
        rw [← size];exact invoked image r a b d
      · rw [length];exact fresh_length _ _
      · exact TypedRABSlice.compared image (TypedRABSlice.room size)
          ((Nat.zero_add _).trans length) values
end JsProof.Test262.TypedRABSpecies

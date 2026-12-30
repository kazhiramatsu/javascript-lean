import Test262StringSplitEvalCall

/-! The two loops compare an actual array and a dense expected array.
The expected data are unavailable to the parser and matcher. Every
capture read retains the distinction between undefined and empty text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)
open RegExpExecArguments (read Saw saw)

def compare (h : World) (i k : Nat) : List Datum → Bool
  | [] => true
  | v :: vs => read h i (Assign.indexKey k) v && compare h i (k+1) vs

inductive Compared (h : World) (i : ObjectId) : Nat → List Datum → Prop where
  | done : Compared h i k []
  | more : Saw h i (Assign.indexKey k) v → Compared h i (k+1) vs → Compared h i k (v::vs)

theorem compared (ok : compare h i k xs = true) : Compared h i k xs := by
  induction xs generalizing k with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (saw head) (ih rest)

def agrees (saved : Text) (c : Call) (xs : List Datum) : Bool :=
  match run saved c with
  | none => false
  | some (i,h) => read h i Assign.lengthKey (.number (.ofNat xs.length)) && compare h i 0 xs

def ComparedAll (saved : Text) (c : Call) (xs : List Datum) :=
  ∃ i h, Ran saved c i h ∧ Saw h i Assign.lengthKey (.number (.ofNat xs.length)) ∧
    Compared h i 0 xs

theorem observed (ok : agrees saved c xs = true) : ComparedAll saved c xs := by
  unfold agrees at ok
  split at ok
  next => cases ok
  next i h ranCall =>
    obtain ⟨len,body⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨i,h,ran ranCall,saw len,compared body⟩

end JsProof.Test262.StringSplitEval

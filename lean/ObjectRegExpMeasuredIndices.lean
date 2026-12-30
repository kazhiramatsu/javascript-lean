import ObjectRegExpMeasuredSearch
import ObjectRegExpGroupIndices
import ObjectRegExpIndices

/-! The d flag attaches an array of fresh index pairs. Named and
unnamed paths use the same hit, and distinguish an empty capture from
a capture which did not participate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

namespace JsProof.Objects.RegExpMeasured
open Values (Text)
open RegExpIndices (Span)
open RegExpNames (Names)
open RegExpTracks (State Matcher Continuation Reply Forward Hit portion)


def slots (x : State) (i : Nat) : Nat → List (Option Span)
  | 0 => []
  | n+1 => x.slot i :: slots x (i+1) n

def spans (a : Hit) (ns : Names) := some a.whole :: slots a.stop 1 ns.length

inductive Captures (s : Text) (a : Hit) : Nat → Nat → List (Option Span) → Prop where
  | done : Captures s a i 0 []
  | absent : a.stop.slot i = none → (a.view s).stop.slot i = none →
      Captures s a (i+1) n rs → Captures s a i (n+1) (none::rs)
  | present : a.stop.slot i = some r → r.Valid s →
      (a.view s).stop.slot i = some (portion s r) →
      Captures s a (i+1) n rs → Captures s a i (n+1) (some r::rs)

theorem Selected.captures (ok : Selected s p (some a)) (i n : Nat) :
    Captures s a i n (slots a.stop i n) := by
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    rw [slots]
    cases found : a.stop.slot i with
    | none =>
      exact .absent found (by rw [Hit.view,RegExpTracks.text_slot,found];rfl) (ih _)
    | some r =>
      obtain ⟨valid,text⟩ := ok.span found
      exact .present found valid text (ih _)

variable {S : Type}

def extend (indices : Bool) : RegExpTracks.Extend S := fun proto s ns a i h =>
  if indices then
    if RegExpNames.hasNames ns then RegExpGroupPositions.attach proto s ns a i h
    else RegExpIndices.attach proto s i (spans a ns) h
  else some h

inductive Extended (proto : ObjectId) (s : Text) (ns : Names) (a : Hit) (i : ObjectId)
    (h : Heap S) : Bool → Heap S → Prop where
  | plain : Extended proto s ns a i h false h
  | named : RegExpGroupPositions.Attached proto s ns a i h t →
      Extended proto s ns a i h true t
  | unnamed : RegExpNames.hasNames ns = false →
      RegExpIndices.Attached proto s i (spans a ns) h t → Extended proto s ns a i h true t

theorem extended (ok : extend d proto s ns a i h = some t) :
    Extended proto s ns a i h d t := by
  cases d with
  | false => cases ok;exact .plain
  | true =>
    rw [extend,ite_eq_left rfl] at ok
    split at ok
    · exact .named (RegExpGroupPositions.attached_iff.mp ok)
    next no => exact .unnamed (Bool.eq_false_iff.mpr no) (RegExpIndices.attached ok)

end JsProof.Objects.RegExpMeasured

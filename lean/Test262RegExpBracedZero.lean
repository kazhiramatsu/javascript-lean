import Test262RegExpBracedCompile
import Test262StringBracedPadding

/-! Padded regexp escapes follow the ordinary brace, class and term
parsers for every number of leading zeroes. This derivation avoids
expanding a large List.replicate when replaying a closed certificate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

def packet (n : Nat) (tail : Text) :=
  92 :: 117 :: 123 :: 48 :: (List.replicate n 48 ++ [49,50,51,52,125] ++ tail)

def pattern (box : Bool) (n : Nat) : Text :=
  if box then 91 :: packet n [93] else packet n []

theorem brace_value (n : Nat) (tail : Text) :
    RegExpIdentifier.brace 0 (List.replicate n 48 ++ [49,50,51,52,125] ++ tail) =
      some (0x1234,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    exact ih

theorem reads (inside : Bool) (n : Nat) (tail : Text) :
    RegExpCharacter.read inside (packet n tail) = some (0x1234,tail) :=
  brace_value n tail

theorem member (inside : Bool) (n : Nat) (tail : Text) :
    RegExpCharacter.item inside (packet n tail) = some (.atom (.literal 0x1234),tail) := by
  change (do
    let (u,t) ← RegExpCharacter.read inside (packet n tail)
    return (Member.atom (.literal u),t)) = _
  rw [reads]
  rfl

theorem atom (n : Nat) :
    RegExpCodePoint.atom false (packet n []) = some (⟨[.atom (.literal 0x1234)],false⟩,[]) := by
  change (do
    let (m,t) ← RegExpCharacter.item false (packet n [])
    return (Class.mk [m] false,t)) = _
  rw [member]
  rfl

theorem entry (n : Nat) :
    RegExpCharacter.part (packet n [93]) = some (.atom (.literal 0x1234),[93]) := by
  rw [RegExpCharacter.part,member]
  rfl

theorem members (n k : Nat) :
    RegExpCharacter.parts (k+2) (packet n [93]) = some ([.atom (.literal 0x1234)],[]) := by
  rw [RegExpCharacter.parts]
  change (do
    let (x,t) ← RegExpCharacter.part (packet n [93])
    let (xs,rest) ← RegExpCharacter.parts (k+1) t
    return (x :: xs,rest)) = _
  rw [entry]
  rfl
  intro tail bad
  cases bad

theorem atom_box (n : Nat) :
    RegExpCodePoint.atom false (91 :: packet n [93]) =
      some (⟨[.atom (.literal 0x1234)],false⟩,[]) := by
  let k := (48 :: (List.replicate n 48 ++ [49,50,51,52,125] ++ [93])).length+1
  change (do
    let (ms,t) ← RegExpCharacter.parts (k+2) (packet n [93])
    return (Class.mk ms false,t)) = _
  rw [members]
  rfl

theorem term (box : Bool) (n : Nat) :
    RegExpCodePoint.term false (pattern box n) = some (one 0x1234,[]) := by
  cases box with
  | false =>
    change RegExpCodePoint.term false (packet n []) = _
    rw [RegExpCodePoint.term,atom]
    rfl
    all_goals intro xs bad; cases bad
  | true =>
    change RegExpCodePoint.term false (91 :: packet n [93]) = _
    rw [RegExpCodePoint.term,atom_box]
    rfl
    all_goals intro xs bad; cases bad

end JsProof.Test262.RegExpBraced

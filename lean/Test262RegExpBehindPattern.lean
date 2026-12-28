import ObjectRegExpBehindExec
import Test262RegExpSetScan

/-! Only a nonempty ASCII letter class with greedy plus, or a
positive literal lookahead followed by a backward reference.
Both forms have one unnamed capture and no stateful flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Values (Text)
open Objects.RegExpBehind (Rule Body)

def letter (c : Nat) := decide (65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122)

def sign : Nat → Option Bool
  | 61 => some true
  | 33 => some false
  | _ => none

def pattern : Text → Option Body
  | 40 :: 63 :: 60 :: b :: 40 :: 91 :: rest => do
    let positive ← sign b
    let cs := rest.takeWhile letter
    guard (!cs.isEmpty)
    guard (rest.dropWhile letter = [93,43,41,41,46,92,49])
    return .run positive cs
  | 40 :: 63 :: 61 :: 40 :: rest => do
    let word := rest.takeWhile letter
    guard (!word.isEmpty)
    let 41 :: 41 :: 40 :: 63 :: 60 :: b :: 92 :: 49 :: 41 :: tail := rest.dropWhile letter | none
    let positive ← sign b
    guard (tail.all letter)
    return .check positive word tail
  | _ => none

def compile (s f : Text) : Option Rule := do
  let b ← pattern s
  match f with
  | [] => return ⟨b,false⟩
  | [105] => return ⟨b,true⟩
  | _ => none

def layout (s f : Text) := (compile s f).map Rule.layout

theorem one_capture (ok : compile s f = some rule) :
    layout s f = some ⟨.empty,[none],false,false⟩ := by rw [layout,ok];rfl

end JsProof.Test262.RegExpBehind

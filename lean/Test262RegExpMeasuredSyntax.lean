import ObjectRegExpMeasuredExec
import Test262RegExpTrackPattern

/-! A single-digit numbered reference must be a maximal decimal
token. Resolve named references only after collecting the names of all
alternatives. The only supported quantifier is an exact repeat. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open RegExpNameGrammar (key)

def digit (n : Nat) := decide (48 ≤ n ∧ n ≤ 57)

def atom : Text → Option (Term × Text)
  | 92 :: 107 :: 60 :: input => do
    let (name,tail) ← key input
    return (.named name,tail)
  | 92 :: 119 :: xs => some (.atom .wordChar,xs)
  | 92 :: 100 :: xs => some (.atom .digit,xs)
  | 92 :: n :: xs => do
    guard (49 ≤ n && n ≤ 57 && !xs.head?.any digit)
    return (.number (n-48),xs)
  | 46 :: xs => some (.atom (.dot false),xs)
  | c :: xs => do
    guard (65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57 ∨
      c = 95 ∨ c = 60 ∨ c = 62 ∨ c = 32)
    return (.atom (.literal c),xs)
  | [] => none

def quantify (p : Term) : Text → Term × Text
  | 123 :: c :: 125 :: rest =>
    if digit c then (.times (c-48) p,rest) else (p,123 :: c :: 125 :: rest)
  | rest => (p,rest)

def wrap (p : Term) : Option (Option Text) → Term
  | none => p
  | some k => .capture k p

def append : Term → Term → Term
  | .empty,q => q
  | p,q => .seq p q

def expression : Nat → Term → Text → Option (Term × Text)
  | _,p,[] => some (p,[])
  | _,p,41 :: tail => some (p,41 :: tail)
  | n+1,p,124 :: tail => do
    let (q,rest) ← expression n .empty tail
    return (.alt p q,rest)
  | n+1,p,40 :: tail => do
    let (k,xs) ← RegExpTrack.group tail
    let (q,41 :: rest) ← expression n .empty xs | none
    let (piece,more) := quantify (wrap q k) rest
    expression n (append p piece) more
  | n+1,p,94 :: tail => expression n (append p (.mark false)) tail
  | n+1,p,36 :: tail => expression n (append p (.mark true)) tail
  | n+1,p,c :: tail => do
    let (q,rest) ← atom (c :: tail)
    let (piece,more) := quantify q rest
    expression n (append p piece) more
  | _,_,_ => none

end JsProof.Test262.RegExpMeasured

import ObjectRegExpFoldEdgeExec
import Test262RegExpFold
import Test262GlobalNames

/-! Recognize ASCII letters and digits, fixed Unicode escapes and
word boundaries, optionally enclosed in one capturing group. Two
unused scalar declarations are allowed for script bookkeeping. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldEdge
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpFault (Input)

abbrev lexAll := RegExpUnicodeScan.lexAll

def hex (n : Nat) :=
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)

def safe : Text → Bool
  | [] => true
  | 92 :: 98 :: tail | 92 :: 66 :: tail => safe tail
  | 92 :: 117 :: a :: b :: c :: d :: tail => hex a && hex b && hex c && hex d && safe tail
  | c :: tail => (c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) ||
      (97 ≤ c && c ≤ 122)) && safe tail

def inside : Text → Option (Enclosure × Text)
  | 40 :: cs =>
    match cs.reverse with
    | 43 :: 41 :: rest => some (.repeated,rest.reverse)
    | 41 :: rest => some (.capture,rest.reverse)
    | _ => none
  | cs => some (.plain,cs)

def pattern (s : String) : Option (Enclosure × Input) := do
  let p ← RegExpModifier.spelling s
  let (b,body) ← inside p.pattern
  guard (!body.isEmpty && safe body)
  let inner := {p with pattern := body}
  guard ([[],[105],[117],[105,117],[117,105]].contains p.code &&
    (RegExpFold.compile inner).isSome)
  return (b,inner)

structure Group where
  shape : Enclosure
  input : Input
  subject : Text
  expected : Bool
  deriving Lean.ToExpr

abbrev Program := List Group

def groups : Tokens → Option Program
  | [] => some []
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word rx ::
    .dot :: .word "test" :: .lp :: .text s :: .rp :: .comma :: .word b ::
    .rp :: .semi :: tail => do
    guard ((b == "true" || b == "false") && Objects.RegExpFold.supported s)
    let (shape,p) ← pattern rx
    return ⟨shape,p,s,b == "true"⟩ :: (← groups tail)
  | _ => none

def inert (s : String) :=
  Realm.scriptIdentifier s && !["assert","eval","arguments","compareArray"].contains s

def header : Tokens → Option Tokens
  | .word "var" :: .word key :: .gt :: .decimal _ :: .semi ::
    .word "var" :: .word name :: .gt :: .text _ :: .semi :: ts => do
    guard (inert key && inert name && key != name)
    return ts
  | ts => some ts

def parse (ts : Lex.Tokens) : Option Program := do
  let tail ← header (ts.map Lex.Token.kind)
  guard (!tail.isEmpty)
  groups tail

end JsProof.Test262.RegExpFoldEdge

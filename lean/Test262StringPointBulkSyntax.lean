import Test262StringPointBulkScript
import Test262RegExpFlagEntriesScan
import Test262RegExpArrowScan

/-! Each physical statement is read independently. Both operators
in the condition must be contiguous and the increment direction is
checked. Numeric exponents use the shared binary64 literal reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '-', '-' :: xs => some (.word "--",2,xs)
  | '>', '=' :: xs => some (.word ">=",2,xs)
  | '*', _ => some (.word "*",1,cs)
  | '/', _ => some (.word "/",1,cs)
  | _, _ => RegExpFlagEntriesScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def lex (s : String) : Option Tokens := do
  let cs := bytes s
  guard (!cs.contains '\n' && StringLiteralScan.compatible cs)
  let ts ← scan 0 false [] s.utf8ByteSize cs
  guard (RegExpArrowScan.permitted ts)
  return ts.map Lex.Token.kind

def safe (n : Nat) := decide (n ≤ 9007199254740991)

def point : Reader Formula
  | .decimal a :: .sign false :: .decimal b :: ts => do
    guard (safe a && safe b)
    return (.add a b,ts)
  | .decimal n :: tail => do guard (safe n);return (.literal n,tail)
  | _ => none

def argumentOf : Reader Argument
  | .word "undefined" :: ts => some (.literal .undef,ts)
  | .word "false" :: ts => some (.literal (.flag false),ts)
  | .word "true" :: ts => some (.literal (.flag true),ts)
  | .word "null" :: ts => some (.literal .null,ts)
  | .word "Infinity" :: ts => some (.literal (.number .posInfinity),ts)
  | .word "NaN" :: ts => some (.literal (.number .nan),ts)
  | .text s :: ts => some (.literal (.text s),ts)
  | .lc :: .rc :: ts => some (.empty,ts)
  | .fraction n e :: ts => do
    let v ← Decimal.ofParts false n e
    return (.literal (.number v),ts)
  | .sign true :: .decimal n :: ts => do
    guard (safe n)
    return (.literal (.number (Number.ofNat n).negate),ts)
  | ts => do
    let (n,rest) ← point ts
    return (.formula n,rest)

def params : Nat → Reader (List Argument)
  | 0, _ => none
  | _+1, .rp :: ts => some ([],ts)
  | k+1, ts => do
    let (v,rest) ← argumentOf ts
    match rest with
    | .rp :: tail => some ([v],tail)
    | .comma :: tail => do
      let (vs,left) ← params k tail
      return (v :: vs,left)
    | _ => none

inductive Item where
  | trivia
  | execute (step : Command)
  | counter
  | empty
  | test
  | push (formula : Formula)
  | endWhile
  | invoke
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

end JsProof.Test262.StringPointBulk

import ObjectRegExpCaseIntervals
import Test262RegExpFoldClassReader

/-! Read one or more literal points or inclusive ranges. Restrict
each interval to 16 points and the whole class to 12 pieces. The
single quantifier is a required greedy plus. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldIntervals
open Objects
open Values (Text)
open RegExpSimple (Edition alphabet)
open RegExpCaseIntervals (Span Spec)
open RegExpUnicodeRows (Query Checked)
open TypedArrayBrands (Tokens Reader)
open RegExpFoldClass (Pattern)

structure Group where
  pattern : Pattern
  query : Query
  deriving Lean.ToExpr

abbrev Program := List Group

abbrev lexAll := RegExpUnicodeScan.lexAll

def span : Text → Option (Span × Text) := fun xs => do
  let (lo,tail) ← RegExpCharacter.read true xs
  match tail with
  | 45 :: more =>
    let (hi,rest) ← RegExpCharacter.read true more
    guard (lo ≤ hi && hi < lo+16 && hi < 0x110000)
    return (⟨lo,hi⟩,rest)
  | _ =>
    guard (lo < 0x110000)
    return (⟨lo,lo⟩,tail)

def pieces : Nat → Text → Option (List Span)
  | _,[93,43] => some []
  | n+1,cs => do
    let (x,rest) ← span cs
    return x :: (← pieces n rest)
  | 0,_ => none

def term (xs : Text) : Option Spec := do
  let 91 :: tail := xs | none
  let (neg,body) := match tail with
    | 94 :: cs => (true,cs)
    | cs => (false,cs)
  let spans ← pieces 12 body
  guard (!spans.isEmpty)
  return ⟨spans,neg⟩

def literal (s : String) : Option Pattern := do
  let '/' :: cs := bytes s | none
  let (.literal raw fs,[]) ← RegExpSetScan.pattern false [] cs | none
  guard (Pattern.accepted ⟨raw,fs⟩ && (term raw).isSome)
  return ⟨raw,fs⟩

def groups : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let ((source,q),tail) ← RegExpUnicodeRows.row ts
    guard (q.subject.length ≤ 48)
    return ⟨← literal source,q⟩ :: (← groups n tail)
  | 0,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  groups 24 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpFoldIntervals

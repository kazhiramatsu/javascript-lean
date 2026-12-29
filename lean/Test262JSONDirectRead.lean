import Test262JSONDirectRun
import Test262NumberRangeTerms

/-! Exact Script entry points for calls without a reviver. For an
assert.throws callback the entire body must be a single parse call.
String concatenation accepts only literal string operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONDirect
open Values
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := NumberRange.lexAll

def join : Nat → Text → Reader Literal
  | 0,_,_ => none
  | fuel+1,front,.plus :: .str next :: rest => join fuel (front ++ next) rest
  | _+1,front,ts => some (.plain (.text front),ts)

def numeric (negative : Bool) : Reader Literal
  | .number n :: rest =>
    let x := Number.ofNat n
    some (.plain (.number (if negative then x.negate else x)),rest)
  | .tenths n k :: rest => some (.decimal negative n k,rest)
  | .word "Infinity" :: rest =>
    some (.plain (.number (if negative then .negInfinity else .posInfinity)),rest)
  | .word "NaN" :: rest => some (.plain (.number .nan),rest)
  | _ => none

def literal : Reader Literal
  | .str s :: rest => join 32 s rest
  | .word "true" :: rest => some (.plain (.flag true),rest)
  | .word "false" :: rest => some (.plain (.flag false),rest)
  | .word "undefined" :: rest => some (.plain .undef,rest)
  | .word "null" :: rest => some (.plain .null,rest)
  | .minus :: rest => numeric true rest
  | .plus :: rest => numeric false rest
  | ts => numeric false ts

def argument : Reader Operand
  | .rp::rest => some (.scalar (.plain .undef),rest)
  | ts => do
    match literal ts with
    | some (l,.rp::rest) => some (.scalar l,rest)
    | _ =>
      let .word name :: .rp :: rest := ts | none
      guard (BoundInvocation.identifier name)
      return (.symbol name,rest)

def call (ts : Input) : Option (Operand × Input) := do
  argument (← consume [.word "JSON",.dot,.word "parse",.lp] ts)

def callback (ts : Input) : Option (Operand × Input) := do
  let (a,tail) ← call (← consume [.word "function",.lp,.rp,.lc] ts)
  match tail with
  | .semi :: .rc :: rest | .rc :: rest => some (a,rest)
  | _ => none

def error : String → Option Expected
  | "SyntaxError" => some .syntaxError
  | "TypeError" => some .typeError
  | _ => none

def line : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,.comma::rest) ← call ts | none
    let (want,tail) ← literal rest
    return (.observe a (.same want),← finish tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma :: ts => do
    let want ← error err
    let (a,tail) ← callback ts
    return (.observe a want,← finish tail)
  | .word "var" :: .word name :: .eq :: .word "Symbol" ::
      .lp :: .str _ :: .rp :: .semi :: tail => do
    guard (BoundInvocation.identifier name)
    return (.create name,tail)
  | ts => do
    let (a,.semi::tail) ← call ts | none
    return (.observe a .completes,tail)

def lines : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,ts => do
    let (s,rest) ← line ts
    return s :: (← lines fuel rest)

def parse (ts : Runtime.Tokens) := lines (ts.length+1) (NumberRange.separated ts)

end JsProof.Test262.JSONDirect

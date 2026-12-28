import Test262TemporalClockBindings
import Test262TemporalInvalidLex

/-!
A slash between the getter and an integer BigInt literal has the
division lexical goal. Recognize comments before that punctuator.
The two comparisons, their directions and their bound operands are
independent syntax positions, followed by concrete string diagnostics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalClock
open Objects Objects.Temporal Objects.Temporal.Now
open Values (Number Text)
open GeneratorMeta (V key str ascii)

abbrev Tokens := TemporalLex.Tokens
def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/',('/'::_) | '/',('*'::_) => Runtime.Lex.read false line c cs
  | '/','='::_ => none
  | '/',_ => some (.symbol (.word "/"),cs)
  | '<','='::tail => some (.symbol (.word "<="),tail)
  | '>','='::tail => some (.symbol (.word ">="),tail)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (part,t) ← piece line c cs
    match part with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported clock comparison token"

structure Program where
  divisor : Nat
  lo : Text
  hi : Text
  deriving Lean.ToExpr

open TemporalLex (take string)
def date (x : String) := take [.word "var",.word x,.eq,.word "Date",.dot,.word "now",.lp,.rp,.semi]

def assertion (op other : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (msg,t) ← string (← take [.word "assert",.lp,.word "seconds",.word op,.word other,.comma] ts)
  return (msg,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← date "nowBefore" ts
  let ⟨.big n,_⟩::t ← take [.word "var",.word "seconds",.eq,.word "Number",.lp,
    .word "Temporal",.dot,.word "Now",.dot,.word "instant",.lp,.rp,.dot,
    .word "epochNanoseconds",.word "/"] t | none
  let t ← date "nowAfter" (← take [.rp,.semi] t)
  let (lo,t) ← assertion ">=" "nowBefore" t
  let (hi,[]) ← assertion "<=" "nowAfter" t | none
  return ⟨n,lo,hi⟩

def check (p : Program) := decide (p.divisor = 1000000)

end JsProof.Test262.TemporalClock

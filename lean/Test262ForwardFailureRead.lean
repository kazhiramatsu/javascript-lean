import Test262ForwardFailureTerms

/-! The typeof branch may call different methods. The taken arm must
itself raise a TypeError. A successful call would reach the trailing
Test262Error and fail the instanceof assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardFailure
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)
open FunctionGate (method finalCall safeThrow)

def namedRegex (x : String) : Reader (Objects.FunctionGate.Method × List Argument)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word m :: .dot ::
    .word "call" :: .lp :: .word y :: .comma :: ts => do
    guard (x == y)
    let (args,more) ← argumentsOf 32 ts
    return ((← method m,args),more)
  | _ => none

def fallback : Input → Bool
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .str _ :: .plus ::
    .str _ :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word e :: .rp :: .lc ::
    .word "assert" :: .lp :: .word x :: .word "instanceof" :: .word "TypeError" :: ts =>
    BoundInvocation.identifier e && e == x && match finalCall ts with
      | some [.rc,.rc] => true
      | _ => false
  | _ => false

def choose : Input → Option Program
  | .word "var" :: .word x :: .eq :: .lp :: .word pattern :: .rp :: .semi ::
    .word "if" :: .lp :: .word "typeof" :: .word y :: .same :: .str tag :: .rp :: .lc :: ts => do
    guard (BoundInvocation.identifier x && x == y && tag == Assignments.ascii "function")
    let src ← regexp pattern
    let ((yes,a),.rc :: .word "else" :: .lc :: .word "try" :: .lc :: more) ←
      namedRegex x ts | none
    let ((no,b),endGuard) ← namedRegex x more
    guard (fallback endGuard)
    return .conditional ⟨src,yes,a,no,b⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (safeThrow ts)
  let xs := ts.map Runtime.Token.lexeme
  if let some p := choose xs then return p
  let (env,rest) ← fixture xs
  return .probes (globalName env).isSome (← probes env 32 rest)

theorem protected_throw (line : Bool) (next : Runtime.Lexeme) (ts : Tokens) :
    parse (⟨.word "throw",line⟩ :: ⟨next,true⟩ :: ts) = none := rfl

end JsProof.Test262.ForwardFailure

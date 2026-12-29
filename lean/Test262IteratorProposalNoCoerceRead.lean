import Test262IteratorProposalNoCoerceRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalNoCoerce
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines bool)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalGenerator (Expression omitted)

abbrev lexAll := BoundInvocation.lexAll

def generator (ts : Input) : Option (String × Input) := do
  let .word "let" :: .word it :: .eq :: ts := ts | none
  guard (BoundInvocation.identifier it)
  return (it,← consume [.lp,.word "function",.star,.lp,.rp,.lc,.rc,.rp,.lp,.rp,.semi] ts)

def literal : Reader Expression
  | .word "Symbol" :: .lp :: .rp :: t => some (.symbol,t)
  | .lc :: .rc :: t => some (.empty,t)
  | .lb :: .number n :: .rb :: t => some (.array [n],t)
  | .lb :: .rb :: t => some (.array [],t)
  | ts => do
    let (x,t) ← IteratorProposalValidation.expression ts
    return (.simple x,t)

def actuals : Reader (Expression × Expression) := fun ts => do
  if let .rp :: t := ts then return ((omitted,omitted),t)
  let (x,t) ← literal ts
  if let .rp :: t := t then return ((x,omitted),t)
  let (y,.rp :: t) ← literal (← consume [.comma] t) | none
  return ((x,y),t)

def method : String → Option IteratorProposal.Method
  | "chunks" => some .chunks
  | "windows" => some .windows
  | _ => none

def invocation (it : String) : Reader (IteratorProposal.Method × Bool) := fun ts => do
  let .word err :: ts ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (err == "TypeError" || err == "RangeError")
  let .word name :: .lp :: ts ← consume [.comma,.lp,.rp,.arrow,.lc,.word it,.dot] ts | none
  return ((← method name,err == "TypeError"),ts)

def hook (x : String) : Reader Expression := fun ts => do
  let .lc :: .word fn :: .lp :: .rp :: .lc :: t := ts | none
  guard (fn == "valueOf" || fn == "toString")
  let (.constant result,t) ← IteratorProposalValidation.expression
    (← consume [.word x,.eq,.word "true",.semi,.word "return"] t) | none
  let t ← consume [.semi,.rc] t
  let t := (consume [.comma] t).getD t
  return (.hook (fn == "valueOf") result,← consume [.rc,.rp] t)

def assertion (it : String) (seen : List String) : Reader (Trial × List String) := fun ts => do
  if let .word "let" :: .word marker :: .eq :: .word "false" :: .semi :: t := ts then
    guard (distinct (it :: marker :: seen))
    let ((m,err),t) ← invocation it t
    let (x,t) ← hook marker t
    let t ← finish (← consume [.semi,.rc] t)
    let .word obs :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word marker,.comma] t
      | none
    return ((⟨m,x,omitted,err,← bool obs⟩,marker::seen),← finish t)
  let ((m,err),t) ← invocation it ts
  let ((a,b),t) ← actuals t
  return ((⟨m,a,b,err,false⟩,seen),← finish (← consume [.semi,.rc] t))

def trials (it : String) : Nat → List String → Input → Option (List Trial)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,seen,ts => do
    let ((a,updated),t) ← assertion it seen ts
    return a :: (← trials it n updated t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let (it,t) ← generator (ts.map Runtime.Token.lexeme)
  let first :: rest ← trials it 18 [] t | none
  return ⟨first::rest⟩

end JsProof.Test262.IteratorProposalNoCoerce

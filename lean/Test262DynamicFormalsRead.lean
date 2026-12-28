import Test262DynamicFormalsRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFormals
open BoundInvocation (Reader Input)
open Values (Text)

abbrev lexAll := FunctionGate.lexAll

def parts : Nat → Reader (List Text)
  | _,.rp :: ts => some ([],ts)
  | _+1,.str text :: .rp :: ts => some ([text],ts)
  | n+1,.str text :: .comma :: ts => do
    let (xs,rest) ← parts n ts
    return (text::xs,rest)
  | _,_ => none

def invocation (claim : Claim) (ts : Input) : Option (Program × Input) := do
  let (form,rest) ← DynamicFunction.mode ts
  let (xs,.semi :: tail) ← parts rest.length rest | none
  return (⟨form,xs,claim⟩,tail)

def normal (name : Option String) (ts : Input) : Option Program := do
  let (p,[]) ← invocation (.normal name) ts | none
  return p

def reader : Input → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (p,.rc :: rest) ← invocation .syntaxError ts | none
    match rest with
    | [.rp,.semi] | [.comma,.str _,.rp,.semi] => return p
    | _ => none
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    normal (some name) ts
  | ts => normal none ts

def parse (ts : Runtime.Tokens) : Option Program := do
  guard (DynamicFunction.gaps ts)
  reader (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Runtime.Tokens} {p : Program} (ok : parse ts = some p) :
    DynamicFunction.gaps ts = true ∧ reader (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.DynamicFormals

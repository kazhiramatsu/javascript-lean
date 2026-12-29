import Test262IteratorClosureTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorClosure
open BoundInvocation (Input Reader)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def argument : Reader (FunctionArg × Option String)
  | .word "const" :: .word x :: .eq :: .word "new" :: ts =>
    some ((.missing,none),.word "const" :: .word x :: .eq :: .word "new" :: ts)
  | .word "const" :: .word x :: .eq :: ts => do
    let (body,tail) ← lambda ts
    return ((body,some x),tail)
  | _ => none

def inspectIf (it : String) (f : Option Field) (ts : Input) : Option (Option Bool × Input) := do
  if f.isNone then return (none,ts)
  let (b,t) ← observe it ts
  return (some b,t)

def parseClass (cls : String) (ts : Input) : Option Program := do
  let start ← guardFrom cls "Iterator" ts
  let (next,rest) ← nextBody (← consume [.word "next",.lp,.rp,.lc] start)
  let (field,t) ← fieldDecl rest
  let ((fn,label),t) ← argument t
  let (it,t) ← declareIterator cls label.toList t
  let (pre,t) ← inspectIf it field t
  let ((err,m),t) ← assertion it t
  guard (err == "Error" || err == "TypeError")
  guard (decide (m = .toArray) == label.isNone)
  let args := label.toList.map Runtime.Lexeme.word
  let t ← PrototypeGlobals.finish (← consume (args ++ [.rp]) t)
  let (post,[]) ← inspectIf it field t | none
  return ⟨next,field,fn,⟨m,pre,post⟩,err⟩

def decode : Input → Option Program
  | .word "class" :: .word cls :: ts => parseClass cls ts
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorClosure

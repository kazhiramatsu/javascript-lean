import Test262IteratorTrapLex

/-! Parse the logged proxy and its complete comparison, checking
that the class, receiver, handler, method, log and callback argument
belong to the parsed declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorTrap
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume lines)
open IteratorPlan (Method)

def strings : Nat → Reader (List Values.Text)
  | _,.rb :: t => some ([],t)
  | n+1,.str x :: t => do
    if let .rb :: tail := t then return ([x],tail)
    let (xs,tail) ← strings n (← consume [.comma] t)
    return (x::xs,tail)
  | _,_ => none

def comparison (log : String) (ts : Input) : Option (List Values.Text) := do
  let t ← consume [.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] ts
  let (xs,tail) ← strings 40 t
  let [] ← PrototypeGlobals.finish tail | none
  return xs

def constructor (n : Names) (cls : String) (ts : Input) : Option (String × Input) := do
  let .word "const" :: .word it :: .eq :: t := ts | none
  guard (distinct [it,cls,n.handler,n.log])
  return (it,← consume [.word "new",.word "Proxy",.lp,.word "new",.word cls,.lp,.rp,
    .comma,.word n.handler,.rp,.semi] t)

def decode (ts : Input) : Option Program := do
  let (n,.word "class" :: .word cls :: ts) ← forwarding ts | none
  let body ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.rp,.lc,.word "return",
    .lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc] ts
  let (it,t) ← constructor n cls body
  let .word error :: t ← consume [.word "assert",.dot,.word "throws",.lp] t | none
  guard (error == "TypeError" || error == "RangeError")
  let .word k :: .lp :: t ← consume [.comma,.lp,.rp,.arrow,.word it,.dot] t | none
  let m ← Method.ofName k
  guard (functionMethod m)
  let (v,.rp :: t) ← scalar t | none
  let xs ← comparison n.log (← PrototypeGlobals.finish t)
  return ⟨m,v,error == "TypeError",xs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorTrap

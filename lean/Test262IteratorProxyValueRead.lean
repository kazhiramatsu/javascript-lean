import Test262IteratorProxyValueRun

/-! The trap compares its second formal parameter with an actual
string literal. The new error instance, class declarations, iterator
binding, and both observation sites are checked independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyValue
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume lines bool)
open IteratorClosure (observe assertion declareIterator guardFrom)
open IteratorPlan (Method)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def readTrap (name : String) (ts : Input) : Option (Trap × Input) := do
  let .word done :: tail ← consume [.word "return",.word "new",.word "Proxy",.lp,.lc,
    .word "done",.colon] ts | none
  let .word a :: .comma :: .word b :: .comma :: .word c :: rest ←
    consume [.rc,.comma,.lc,.word "get",.colon,.lp] tail | none
  guard (distinct [name,a,b,c])
  let .str key :: rest ← consume [.rp,.arrow,.lc,.word "if",.lp,.word b,.same] rest | none
  let (v,t) ← scalar (← consume [.rp,.word "throw",.word "new",.word name,.lp,.rp,
    .semi,.word "return"] rest)
  return (⟨← bool done,key,v⟩,← consume [.semi,.rc,.rc,.rp,.semi,.rc] t)

def members (err : String) (ts : Input) : Option ((Trap × Bool) × Input) := do
  let (p,.word "closed" :: .eq :: .word init :: tail) ←
    readTrap err (← consume [.word "next",.lp,.rp,.lc] ts) | none
  let t ← consume [.semi,.word "return",.lp,.rp,.lc,.word "closed",.eq,
    .word "true",.semi,.rc,.rc] tail
  return ((p,← bool init),t)

def arguments (m : Method) (ts : Input) : Option (Option Values.Datum × Input) := do
  if m = .toArray then return (none,← consume [.rp] ts)
  let tail ← IteratorInputs.closure ts
  if let .comma :: rest := tail then
    guard (decide (m = .reduce))
    let (d,.rp :: t) ← scalar rest | none
    return (some d,t)
  return (none,← consume [.rp] tail)

def decode (ts : Input) : Option Program := do
  let .word "class" :: .word err :: t := ts | none
  let .rc :: .word "class" :: .word cls :: t ← guardFrom err "Error" t | none
  let ((spec,initial),t) ← members err (← guardFrom cls "Iterator" t)
  let (it,t) ← declareIterator cls [err] t
  let (pre,t) ← observe it t
  let ((wanted,m),t) ← assertion it t
  guard (wanted == err || wanted == "Error")
  let (seed,t) ← arguments m t
  let (post,[]) ← observe it (← PrototypeGlobals.finish t) | none
  return ⟨spec,initial,⟨m,some pre,some post⟩,seed,wanted == err⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorProxyValue

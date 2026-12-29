import Test262IteratorLiveObserve

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorLive
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (lines)

abbrev lexAll := IteratorAdapt.lexAll

def command (s : Scope) : Reader (Command × Scope)
  | .word "let" :: t => declare s true t
  | .word "const" :: t => declare s false t
  | .word x :: .eq :: t => do
    guard (s.rewritable.contains x)
    let (cmd,rest) ← observations s (some x) t
    return ((cmd,s),rest)
  | ts => do
    let (cmd,rest) ← expression s ts
    return ((cmd,s),rest)

def commands : Nat → Scope → Input → Option (List Command)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,s,ts => do
    let ((next,t),tail) ← command s ts
    return next :: (← commands n t tail)

def decode (ts : Input) : Option Program := do
  let ((spec,src,names),t) ← declarations ts
  let ((wrapper,self),t) ← conversion src names t
  let c :: cs ← commands 12 ⟨src,wrapper,wrapper :: names,[]⟩ t | none
  return ⟨spec,self,c :: cs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorLive

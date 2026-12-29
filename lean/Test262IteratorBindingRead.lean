import Test262IteratorBindingTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorBinding
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (lines)

abbrev lexAll := IteratorAdapt.lexAll

def tests (read : Reader Test) : Nat → Input → Option (List Test)
  | _,[.rc] => some []
  | 0,_ => none
  | n+1,t => do
    let (q,tail) ← read t
    return q :: (← tests read n tail)

def decode (ts : Input) : Option Program := do
  let .word "const" :: .word array :: .eq :: .lb :: t := ts | none
  let ((mode,a),t) ← factoryItem t
  let (as,t) ← rest mode 10 t
  let (fn,t) ← IteratorLazy.outer [] array t
  let read := match mode with
    | .direct => directTest fn
    | _ => factoryTest fn
  let q :: qs ← tests read 20 t | none
  return ⟨mode,a::as,q::qs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorBinding

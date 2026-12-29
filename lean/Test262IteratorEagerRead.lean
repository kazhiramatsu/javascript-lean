import Test262IteratorEagerTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorEager
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open IteratorPlan (Method)

def assertion := consume [.word "assert",.dot,.word "sameValue",.lp]

def observedLog (name : String) (ts : Input) : Option ((Values.Text × Values.Text) × Input) := do
  let .str sep :: .rp :: .comma :: .str expected :: tail ←
    consume [.word name,.dot,.word "join",.lp] (← assertion ts) | none
  return ((sep,expected),← finish tail)

def result (items : List Nat) (m : Method) (body : FunctionBody)
    (log : Option String) (ts : Input) : Option (Exercise × Input) := do
  guard (body.supports m && body.records == log.isSome)
  let (seed,tail) ← match ts with
    | .comma :: t => do
      guard (decide (m = Method.reduce))
      let (d,t) ← scalar t
      some (some d,t)
    | _ => some (none,ts)
  let (d,t) ← scalar (← consume [.rp,.comma] tail)
  let rest ← finish t
  match log with
  | none => return (⟨items,m,body,seed,d,none⟩,rest)
  | some name =>
    let (expected,after) ← observedLog name rest
    return (⟨items,m,body,seed,d,some expected⟩,after)

def inlineCall (ts : Input) : Option (Exercise × Input) := do
  let (xs,.dot :: .word method :: .lp :: tail) ← literal (← assertion ts) | none
  let (body,t) ← lambda none tail
  result xs (← Method.ofName method) body none t

def namedCall (s : Bindings) (ts : Input) : Option (Exercise × Input) := do
  let some (it,items) := s.iter | none
  let some (fn,body) := s.fn | none
  guard (distinct (it :: fn :: s.log.toList))
  let .word method :: .lp :: .word arg :: tail ← consume [.word it,.dot] (← assertion ts) | none
  guard (fn == arg)
  result items (← Method.ofName method) body s.log tail

def decode (ts : Input) : Option Program := do
  let (p,tail) ← match ts with
    | .word "const" :: _ => do
      let (s,t) ← declarations 3 {} ts
      namedCall s t
    | _ => inlineCall ts
  if tail.isEmpty then return [p]
  let (q,[]) ← inlineCall tail | none
  return [p,q]

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorEager

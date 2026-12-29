import Test262IteratorProposalRetainedSteps

set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.IteratorProposalRetained
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorProposalValidation (lines expression)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def access (x field : String) := consume [.word "assert",.dot,.word "sameValue",.lp,
  .word x,.dot,.word field]

def step (it name : String) : Reader Expected := fun ts => do
  let t ← consume [.eq,.word it,.dot,.word "next",.lp,.rp,.semi] ts
  let .comma :: .word done :: t ← access name "done" t | none
  let .comma :: token :: t ← access name "value" (← finish t) | none
  let v ← match token with
    | .word "undefined" => some none
    | .number n => some (some n)
    | _ => none
  return (⟨← bool done,v⟩,← finish t)

def rest (it name : String) : Nat → Input → Option (List Expected)
  | _,[] => some []
  | n+1,.word x :: t => do
    guard (x == name)
    let (r,t) ← step it name t
    return r :: (← rest it name n t)
  | _,_ => none

def decode (ts : Input) : Option Program := do
  let .word "let" :: .word it :: .eq :: .lb :: ts := ts | none
  let (ns,t) ← IteratorProposalGroups.listing 16 ts
  let t ← consume [.dot,.word "values",.lp,.rp,.semi] t
  let t ← finish (← consume [.comma,.word "undefined"] (← access it "return" t))
  let (item,.rp :: .comma :: .word b :: t) ← expression (← consume [.lp] (← access it "includes" t))
    | none
  let .word "let" :: .word name :: t ← finish t | none
  guard (distinct [it,name])
  let (r,t) ← step it name t
  return ⟨ns,item,← bool b,r :: (← rest it name 12 t)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalRetained

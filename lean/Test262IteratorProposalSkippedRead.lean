import Test262IteratorProposalSkippedTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalSkipped
open BoundInvocation (Reader Input distinct)
open PrototypeGuards (consume)
open IteratorProposalValidation (lines)
open JsProof.Test262.Runtime (Tokens)

def callsOf (fn : String) : Nat → Input → Option (List Call)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (v,.comma :: .str label :: .rp :: .semi :: t) ← literalArg (← consume [.word fn,.lp] t) | none
    return ⟨v,label⟩::(← callsOf fn n t)

def labeled (label : String) (ts : Input) : Option Input := do
  let .str _ :: .rp :: .semi :: t ← consume [.comma,.word label,.plus] ts | none
  return t

def wrapper (ts : Input) : Option Program := do
  let .word fn :: .lp :: .word arg :: .comma :: .word label :: .rp :: .lc :: t := ts | none
  let ((closed,it),t) ← source t
  guard (distinct [fn,arg,label,closed,it])
  let ((err,item),t) ← assertion it t
  let t ← labeled label (← consume [.word arg,.rp,.semi,.rc] t)
  let (seen,t) ← flag closed t
  let q::qs ← callsOf fn 12 (← consume [.rc] (← labeled label t)) | none
  return .wrapper ⟨item,err,seen⟩ (q::qs)

def decode : Input → Option Program
  | .word "function" :: t => wrapper t
  | ts => do
    let ((closed,it),t) ← source ts
    let c::cs ← checks closed it 8 [] t | none
    return .shared (c::cs)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalSkipped

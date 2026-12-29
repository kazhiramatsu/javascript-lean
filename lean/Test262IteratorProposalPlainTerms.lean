import Test262IteratorProposalPlainRun
import Test262IteratorProposalInterleaveTerms
import Test262IteratorProposalOrderTerms

/-! Only the two exact counter updates used by the getter are
admitted. A spaced pair of minus signs cannot act as decrement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalPlain
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open IteratorProposalValidation (objectEnd)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '-','-'::t => some (.symbol (.word "--"),t)
  | '>','='::t => some (.symbol (.word ">="),t)
  | '?',t => some (.symbol (.word "?"),t)
  | c,t => IteratorProposalGroups.piece line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | JsProof.reject "syntax" "unsupported iterator counter token"
  return ts

def getterHead := consume [.word "get",.word "next",.lp,.rp,.lc]

def getterEnd (t : Input) := do
  objectEnd (← consume [.rc,.semi,.rc] t)

def ended : Input := [.lc,.word "done",.colon,.word "true",.comma,
  .word "value",.colon,.word "undefined",.rc]

def literalHead : Input := [.lc,.word "done",.colon,.word "false",.comma,
  .word "value",.colon]

def counter (names : List String) : Reader (String × Nat) := fun ts => do
  let .word "let" :: .word x :: .eq :: .number n :: .semi :: t := ts | none
  guard (distinct (x::names))
  return ((x,n),← consume [.word "return",.word "function",.lp,.rp,.lc] t)

def plainGetter (it : String) : Reader Nat := fun ts => do
  let ((x,n),t) ← counter [it] (← getterHead ts)
  let t ← consume [.word "--",.word x,.semi,.word "return",.word x,.word ">=",
    .number 0,.word "?"] t
  let t ← consume [.word x,.rc,.colon] (← consume literalHead t)
  return (n,← getterEnd (← consume [.semi] (← consume ended t)))

def inheritedGetter (it gets : String) : Reader Nat := fun ts => do
  let t ← getterHead (← consume [.word "__proto__",.colon,.word "Iterator",
    .dot,.word "prototype",.comma] ts)
  let ((x,n),t) ← counter [it,gets] (← consume [.word "++",.word gets,.semi] t)
  let t ← consume [.word "if",.lp,.word x,.word "<",.number 0,.rp,.lc,.word "return"] t
  let t ← consume literalHead (← consume [.semi,.rc,.word "return"] (← consume ended t))
  return (n,← getterEnd (← consume [.word "--",.word x,.rc,.semi] t))

end JsProof.Test262.IteratorProposalPlain

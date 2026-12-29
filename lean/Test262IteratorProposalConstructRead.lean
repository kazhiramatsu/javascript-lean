import Test262IteratorProposalConstructRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalConstruct
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def lit (n : Nat) : Constructors.Argument := .literal (.number false n)

def actuals : Reader (List Constructors.Argument)
  | .rp :: tail => some ([],tail)
  | .number a :: .rp :: tail => some ([lit a],tail)
  | .number a :: .comma :: .number b :: .rp :: tail => some ([lit a,lit b],tail)
  | _ => none

def receiver (x : String) : Reader Site
  | .word "Iterator" :: .dot :: .word "prototype" :: tail => some (.prototype,tail)
  | .word "class" :: .word "extends" :: .word "Iterator" :: .lc :: .rc :: tail =>
    some (.subclass,tail)
  | .word id :: tail => do
    guard (id == x)
    return (.iterator,tail)
  | _ => none

def body : Input → Option Input
  | .lp :: .rp :: .arrow :: .lc :: .word "new" :: tail
  | .word "function" :: .lp :: .rp :: .lc :: .word "new" :: tail => some tail
  | _ => none

def attemptAt (x : String) : Reader Attempt := fun ts => do
  let .word err :: .comma :: tail ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (err == "TypeError" || err == "RangeError")
  let (site,.dot :: .word m :: .lp :: tail) ← receiver x (← body tail) | none
  let (args,tail) ← actuals tail
  return (⟨site,← IteratorProposal.ofName m,args,err == "TypeError"⟩,
    ← consume [.semi,.rc,.rp,.semi] tail)

def attempts (x : String) : Nat → Input → Option (List Attempt)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (a,tail) ← attemptAt x ts
    return a :: (← attempts x fuel tail)

def suspended : Reader (Option Nat)
  | .word "yield" :: .number n :: .semi :: .rc :: tail => some (some n,tail)
  | .rc :: tail => some (none,tail)
  | _ => none

def decode (ts : Input) : Option Program := do
  let .word f :: .lp :: .rp :: .lc :: ts ← consume [.word "function",.star] ts | none
  let (yielded,.word "let" :: .word x :: .eq :: ts) ← suspended ts | none
  guard (distinct [f,x])
  let tail ← consume [.word f,.lp,.rp,.semi] ts
  let first :: rest ← attempts x 8 tail | none
  return ⟨yielded,first::rest⟩

def yieldLines : Tokens → Bool
  | ⟨.word "yield",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: ts => yieldLines ts
  | [] => true

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalConstruct

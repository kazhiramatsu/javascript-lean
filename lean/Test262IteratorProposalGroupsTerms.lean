import Test262IteratorProposalGroupsSteps

/-! A literal yield list or a tightly lexed ++ loop. In particular
`+ +i` is not an increment and `yield` followed by a line break is
never attached to the next literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalGroups
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '+','+' :: t => some (.symbol (.word "++"),t)
  | c,t => IteratorMapped.piece line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length + 1) true cs | reject "syntax" "unsupported grouped iterator token"
  return ts

def yields : Nat → Reader (List Nat)
  | _,.rc :: ts => some ([],ts)
  | n+1,.word "yield" :: .number x :: .semi :: ts => do
    let (xs,t) ← yields n ts
    return (x::xs,t)
  | _,_ => none

def body : Reader (Option (List Nat))
  | .rp :: .lc :: ts => do
    let (ns,t) ← yields 16 ts
    return (some ns,t)
  | .word param :: .rp :: .lc :: ts => do
    let .word i :: t ← consume [.word "for",.lp,.word "let"] ts | none
    guard (distinct [param,i])
    let t ← consume [.eq,.number 0,.semi,.word i,.word "<",.word param,.semi,
      .word "++",.word i,.rp,.lc] t
    return (none,← consume [.word "yield",.word i,.semi,.rc,.rc] t)
  | _ => none

def listing : Nat → Reader (List Nat)
  | _,.rb :: ts => some ([],ts)
  | n+1,.number k :: ts => do
    if let .rb :: t := ts then return ([k],t)
    let (ns,t) ← listing n (← consume [.comma] ts)
    return (k::ns,t)
  | _,_ => none

def index (x : String) : Reader Nat
  | .word a :: .lb :: .number n :: .rb :: ts => do guard (x == a); return (n,ts)
  | _ => none

def assertion (x : String) : Reader Assertion
  | .lp :: ts => do
    let (i,t) ← index x (← consume [.word "Array",.dot,.word "isArray",.lp] ts)
    return (.array i, ← finish (← consume [.rp] t))
  | .dot :: .word "sameValue" :: .lp :: ts => do
    let .number n :: t ← consume [.word x,.dot,.word "length",.comma] ts | none
    return (.length n, ← finish t)
  | .dot :: .word "compareArray" :: .lp :: ts => do
    let (i,t) ← index x ts
    let (ns,t) ← listing 16 (← consume [.comma,.lb] t)
    return (.items i ns,← finish t)
  | .dot :: .word "notSameValue" :: .lp :: ts => do
    let (i,t) ← index x ts
    let (j,t) ← index x (← consume [.comma] t)
    return (.distinct i j, ← finish t)
  | _ => none

def assertions (x : String) : Nat → Reader (List Assertion)
  | 0,_ => none
  | n+1,.word "assert" :: ts => do
    let (a,t) ← assertion x ts
    let (as,t) ← assertions x n t
    return (a::as,t)
  | _+1,t => some ([],t)

end JsProof.Test262.IteratorProposalGroups

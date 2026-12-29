import Test262IteratorTrapRun
import Test262IteratorEagerLex

/-! Only one interpolation pattern is admitted. The two formal
references are retained as distinct tokens and checked against their
bindings. The spread and rest token must be contiguous. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorTrap
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '.', '.' :: '.' :: t => some (.symbol (.word "..."),t)
  | c,cs => IteratorEager.piece line c cs

def template (cs : List Char) : Option ((String × String) × List Char) := do
  let (k,':' :: ' ' :: '$' :: '{' :: c :: t) ← IteratorEager.interpolation cs | none
  let (.symbol (.word arg),'[' :: '1' :: ']' :: '?' :: '.' :: 't' :: 'o' :: 'S' :: 't' ::
      'r' :: 'i' :: 'n' :: 'g' :: '(' :: ')' :: '}' :: '`' :: tail) ←
    Runtime.Lex.read false false c t | none
  guard (BoundInvocation.identifier arg)
  return ((k,arg),tail)

def marker (x y : String) (line : Bool) (tail : Tokens) : Tokens :=
  ⟨.word "<trap-template>",line⟩ :: ⟨.word x,false⟩ :: ⟨.word y,false⟩ :: tail

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'`' :: t => do
    let ((x,y),rest) ← template t
    return marker x y line (← scan n false rest)
  | n+1,line,c :: cs => do
    let (p,rest) ← piece line c cs
    let tail ← scan n p.after rest
    return p.emit line tail

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported proxy iterator token"
  return ts

structure Names where
  log : String
  handler : String
  key : String
  receiver : String
  args : String

def handler : Reader Names
  | .word "const" :: .word log :: .eq :: .lb :: .rb :: .semi :: .word "const" ::
      .word name :: .eq :: t => do
    let .word target :: .comma :: .word k :: .comma :: .word receiver :: t ←
      consume [.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "get",.colon,.lp] t | none
    let .word args :: t ← consume [.rp,.arrow,.lp,.word "..."] t | none
    guard (distinct [log,name,target,k,receiver,args])
    let t ← consume [.rp,.arrow,.lc,.word log,.dot,.word "push",.lp,.word "<trap-template>",
      .word k,.word args,.rp,.semi] t
    return (⟨log,name,k,receiver,args⟩,t)
  | _ => none

def reflectCall (n : Names) := consume [.word "Reflect",.lb,.word n.key,.rb,.lp,
  .word "...",.word n.args,.rp,.semi]

def handlerEnd := consume [.rc,.comma,.rc,.rp,.semi]

def forwarding (ts : Input) : Option (Names × Input) := do
  let (n,.word "return" :: t) ← handler ts | none
  return (n,← handlerEnd (← reflectCall n t))

end JsProof.Test262.IteratorTrap

import Test262IteratorProposalInheritedSteps

/-! Sibling declarations refer to the same verified parent.
Each construction must name a declared sibling. Each assertion must
operate on the helper it just bound and on the inherited counter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.IteratorProposalInherited
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalValidation (lines)
open IteratorProposalClosing (zero closeMemberRead construct operation)
open IteratorProposalSteps (assertion nextMember)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := IteratorProposalGroups.lexAll

def child (cls : String) : Reader Declaration := fun ts => do
  let .word "class" :: .word name :: .word "extends" :: .word parent :: .lc :: t := ts | none
  guard (parent == cls)
  let (op,t) ← nextMember t
  if let .onRead _ := op then none else return (⟨name,op⟩,← consume [.rc] t)

def children (cls : String) : Nat → Reader (List Declaration)
  | 0,_ => none
  | n+1,.word "class" :: t => do
    let (d,t) ← child cls (.word "class" :: t)
    let (more,t) ← children cls n t
    return (d::more,t)
  | _+1,t => some ([],t)

def query (classes : List String) (counter : String) : Reader (String × Test) := fun ts => do
  let .word "const" :: .word x :: .eq :: .word "new" :: .word c :: t := ts | none
  guard (classes.contains c)
  let (start,t) ← construct c (.word "new" :: .word c :: t)
  let (err,t) ← assertion t
  let (.next,t) ← operation x t | none
  let t ← finish (← consume [.rc] t)
  let .number n :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word counter,.comma] t | none
  return ((x,⟨c,start,err,n⟩),← finish t)

def queries (classes : List String) (counter : String) : Nat → List String → Input → Option (List Test)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,names,t => do
    let ((x,q),t) ← query classes counter t
    guard (distinct (x::names))
    return q::(← queries classes counter n (x::names) t)

def decode (ts : Input) : Option Program := do
  let (count,.word "class" :: .word cls :: .word "extends" :: .word "Iterator" :: .lc :: t) ←
    zero ts | none
  let ((some x,.count),.rc :: t) ← closeMemberRead t | none
  guard (x == count)
  let (ds,t) ← children cls 9 t
  let classes := ds.map Declaration.name
  let names := cls::count::classes
  guard (distinct names)
  let q::qs ← queries classes count 8 names t | none
  return ⟨ds,q::qs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalInherited

import Test262IteratorProposalClosingTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalClosing
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open IteratorProposalSteps (assertion)
open IteratorProposalValidation (lines)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := IteratorProposalGroups.lexAll

def command (env : Env) : Reader (Command × Env) := fun ts => do
  if let some (e,t) := assertion ts then
    let (op,t) ← operation env.it t
    return ((.call op (.throws e),env),← finish (← consume [.rc] t))
  if let some (.word x :: .comma :: .number n :: t) :=
      consume [.word "assert",.dot,.word "sameValue",.lp] ts then
    return ((.count (← env.slot x) n,env),← finish t)
  if let .word "const" :: .word x :: .eq :: t := ts then
    guard (distinct (x::env.names))
    let (op,t) ← operation env.it t
    let (d,t) ← checkStep x t
    return ((.call op (.result d),{env with names := x::env.names}),t)
  if let .word x :: .eq :: t := ts then
    guard (env.canAssign && x == env.it)
    let (a,t) ← construct env.cls t
    return ((.assign a,env),t)
  let (op,t) ← operation env.it ts
  return ((.call op .ignored,env),t)

def commands : Nat → Env → Input → Option (List Command)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,e,t => do
    let ((c,next),t) ← command e t
    return c::(← commands n next t)

def decode (ts : Input) : Option Program := do
  let (vars,t) := counters ts
  let .word "class" :: .word cls :: .word "extends" :: .word "Iterator" :: .lc :: t := t | none
  let ((steps,body),t) ← stepMember t
  let ((returns,close),t) ← closeMemberRead t
  guard (decide (vars = steps.toList ++ returns.toList))
  let .rc :: .word decl :: .word it :: .eq :: t := t | none
  let names := cls::it::vars
  guard (distinct names && (decl == "const" || decl == "let"))
  let (a,t) ← construct cls t
  let c::cs ← commands 16 ⟨cls,it,decl == "let",steps,returns,names⟩ t | none
  return ⟨⟨body,steps.isSome,close⟩,a,c::cs⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalClosing

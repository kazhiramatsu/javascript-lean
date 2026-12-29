import Test262IteratorProposalSkippedSteps

/-! The suffix of a single-digit BigInt is part of its token.
The closed wrapper accepts it immediately before a comma. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalSkipped
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open IteratorProposalValidation (Argument expression sourceLiteral fault)
open Objects.Iteration.Proposal (Fault)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | c,'n' :: ',' :: t =>
    if '0' ≤ c ∧ c ≤ '9' then some (.symbol (.word (String.ofList [c,'n'])),','::t)
    else Runtime.Lex.read false line c ('n'::','::t)
  | c,t => Runtime.Lex.read false line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length + 1) true cs | reject "syntax" "unsupported skippedElements token"
  return ts

def literalArg : Reader InputValue := fun ts => do
  if let .word name :: t := ts then
    if let [c,'n'] := bytes name then
      if '0' ≤ c ∧ c ≤ '9' then return (.big (c.toNat - 48),t)
  let (x,t) ← IteratorProposalNoCoerce.literal ts
  return (.literal x,t)

def decl : Reader String
  | .word "let" :: .word x :: .eq :: .word "false" :: .semi :: t => some (x,t)
  | _ => none

def source : Reader (String × String) := fun ts => do
  let (closed,.word "let" :: .word it :: .eq :: t) ← decl ts | none
  return ((closed,it),← sourceLiteral .method closed t)

def assertion (it : String) : Reader (Fault × Argument) := fun ts => do
  let .word err :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  let t ← consume [.comma,.word "function",.lp,.rp,.lc,.word it,.dot,.word "includes",.lp] t
  let (item,.comma :: t) ← expression t | none
  return ((← fault err,item),t)

def flag (name : String) : Reader Bool := fun ts => do
  let .word x :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts | none
  return (← bool x,t)

def checks (closed it : String) : Nat → List String → Input → Option (List Hook)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,seen,t => do
    let t ← if seen.isEmpty then some t else consume [.word closed,.eq,.word "false",.semi] t
    let (marker,t) ← decl t
    guard (distinct (marker::it::closed::seen))
    let ((err,item),t) ← assertion it t
    let (argument,t) ← IteratorProposalNoCoerce.hook marker t
    let (converted,t) ← flag marker (← finish (← consume [.semi,.rc] t))
    let (expected,t) ← flag closed (← finish t)
    let rest ← checks closed it n (marker::seen) (← finish t)
    return ⟨argument,⟨item,err,expected⟩,converted⟩::rest

end JsProof.Test262.IteratorProposalSkipped

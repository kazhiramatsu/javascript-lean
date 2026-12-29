import Test262HTMLDDAHeritageRun
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Match the subclass body and both instanceof operands literally
by binding identity. Distinct Script bindings prevent shadowing of
the fresh host, ordinary intrinsics and assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAHeritage
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def lexAll := BoundInvocation.lexAll

def distinct (names : List String) : Bool :=
  BoundInvocation.distinct names && names.all fun x =>
    !["Object","TypeError","RangeError","assert","arguments","eval"].contains x

def extend (parent : String) : Reader String
  | .word "class" :: .word name :: t => do
    let t ← consume [.word "extends",.word parent,.lc,.rc] t
    match t with
    | .semi :: rest => return (name,rest)
    | _ => return (name,t)
  | _ => none

def negative (ts : Input) : Option Program := do
  let .word "var" :: .word p :: t := ts | none
  let .word counter :: t ← consume [.eq,.word "$262",.dot,.word "IsHTMLDDA",
    .semi,.word "var"] t | none
  let t ← consume [.eq,.number 0,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word p,.comma,.str (Assignments.ascii "prototype"),.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word counter,.addEq,.number 1,.semi,.rc] t
  let t := match t with | .comma :: t => t | _ => t
  let .word err :: t ← consume [.rc,.rp,.semi,.word "assert",.dot,.word "throws",.lp] t | none
  guard (err == "TypeError" || err == "RangeError")
  let (c,.rc::t) ← extend p (← consume [.comma,.word "function",.lp,.rp,.lc] t) | none
  guard (distinct [p,counter,c])
  let .number n :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,.word counter,.comma]
    (← PrototypeGlobals.finish t) | none
  guard (n ≤ 1)
  let [] ← PrototypeGlobals.finish t | none
  return .superclass (err == "TypeError") n

def assertion (x c : String) (ts : Input) : Option (Bool × Input) := do
  let (same,t) ← BoundInvocation.checkHead ts
  let t ← consume [.word x,.word "instanceof",.word c] t
  if same then
    let .comma :: .word b :: t := t | none
    guard (b == "true" || b == "false")
    return (b == "true",← PrototypeGlobals.finish t)
  return (true,← PrototypeGlobals.finish t)

def positive (ts : Input) : Option Program := do
  let .word "function" :: .word p :: t := ts | none
  let t ← consume [.lp,.rp,.lc,.rc,.word p,.dot,.word "prototype",
    .eq,.word "$262",.dot,.word "IsHTMLDDA",.semi] t
  let (c,.word "var" :: .word x :: t) ← extend p t | none
  guard (distinct [p,c,x])
  let t ← consume [.eq,.word "new",.word c,.lp,.rp,.semi] t
  let (a,t) ← assertion x c t
  let (b,[]) ← assertion x p t | none
  return .prototype a b

def parse (ts : Tokens) : Option Program := do
  let input := ts.map Runtime.Token.lexeme
  match input with
  | .word "var"::_ => negative input
  | _ => positive input

end JsProof.Test262.HTMLDDAHeritage

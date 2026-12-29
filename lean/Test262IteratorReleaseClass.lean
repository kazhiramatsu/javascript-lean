import Test262IteratorReleaseLoop

/-! A closed class, its optional throwing callback declaration, and
the lazy operation array. Parameter shorthand and callback references
are admitted only when bound by the corresponding declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRelease
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume bool)
open IteratorPlan (Apply Method)
open IteratorLive (Body)

def sourceBody : Reader Body
  | .lp :: .word "value" :: .eq :: ts => do
    let (d,.rp :: .lc :: tail) ← scalar ts | none
    let (n,tail) ← IteratorLive.arity tail
    let (answer,.rc :: tail) ← IteratorLive.answerBody (some d) tail | none
    match answer with
    | .parameter _ _ | .plain _ => return (⟨answer,n,none⟩,tail)
    | _ => none
  | ts => do
    let (b,t) ← IteratorLive.methodBody ts
    guard b.close.isNone
    match b.answer with
    | .parameter _ _ | .plain _ => return (b,t)
    | _ => none

def echoDone := consume [.semi,.word "return",.lc,.word "done",.colon,.word "true",
  .comma,.word "value",.rc,.semi,.rc,.rc]

def finalizer : Reader Finalizer
  | .rc :: tail => some (.absent,tail)
  | .word "closeCount" :: .eq :: .number 0 :: ts => do
    let ts ← consume [.semi,.word "return",.lp,.word "value",.rp,.lc,.word "this",.dot,
      .word "closeCount",.increment] ts
    return (.count,← echoDone ts)
  | .word "closed" :: .eq :: .word x :: .semi :: .word "return" :: .lp :: .word "value" :: t => do
    let .word y :: rest ← consume [.rp,.lc,.word "this",.dot,.word "closed",.eq] t | none
    return (.flag ⟨← bool x,← bool y⟩ true,← echoDone rest)
  | ts => do
    let (f,t) ← IteratorLazy.field ts
    return (.flag f false,t)

structure Names where
  cls : String
  error : Option String
  fn : Option String

def Names.scope (n : Names) := n.cls :: n.error.toList ++ n.fn.toList

def classAfter (err : Option String) (ts : Input) : Option ((Names × Spec) × Input) := do
  let .word "class" :: .word cls :: t := ts | none
  let (next,t) ← sourceBody (← consume [.word "extends",.word "Iterator",.lc,.word "next"] t)
  let (f,t) ← finalizer t
  let (fn,t) ← match err with
    | none => some (none,t)
    | some e => do
      let .word "function" :: .word fn :: .lp :: .rp :: .lc :: rest := t | none
      some (some fn,← IteratorClosure.throwBody e rest)
  let names : Names := ⟨cls,err,fn⟩
  guard (distinct names.scope)
  return ((names,⟨next,f,fn.isSome⟩),t)

def declarations : Reader (Names × Spec)
  | .word "class" :: .word e :: .word "extends" :: .word "Error" :: .lc :: .rc :: ts =>
    classAfter (some e) ts
  | ts => classAfter none ts

def throwItems (fn : String) : Nat → Reader (List Apply)
  | _,.rb :: .semi :: t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← IteratorLazy.param ts
    guard (x != fn)
    let .word m :: t ← consume [.word x,.dot] t | none
    guard (m == "map" || m == "filter" || m == "flatMap")
    let q : Apply := ⟨← Method.ofName m,.callable .empty none⟩
    let t ← consume [.lp,.word fn,.rp] t
    if let .rb :: .semi :: tail := t then return ([q],tail)
    let (qs,tail) ← throwItems fn n (← consume [.comma] t)
    return (q::qs,tail)

def actions (names : Names) (ts : Input) : Option ((String × List Apply) × Input) := do
  let some fn := names.fn | IteratorLazy.declaration names.scope ts
  let .word "const" :: .word array :: .eq :: .lb :: t := ts | none
  guard (distinct (array::names.scope))
  let (q::qs,t) ← throwItems fn 10 t | none
  return ((array,q::qs),t)

end JsProof.Test262.IteratorRelease

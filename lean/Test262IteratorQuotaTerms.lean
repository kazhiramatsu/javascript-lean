import Test262IteratorQuotaLex

/-! Read assertions in either property order. Both properties are
ordinary data on fresh iterator results. A loop's result binding has
block scope. Only mutable result declarations admit reassignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.IteratorQuota
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume bool)
open IteratorEager (assertion arrayItems)
open IteratorFrom (ObjectResult)

structure Scope where
  source : Option String
  helper : String
  used : List String
  mutableResults : List String := []

def declaration : Reader (String × Bool)
  | .word k :: .word x :: .eq :: t => do
    guard ((k == "let" || k == "const") && BoundInvocation.identifier x)
    return ((x,k == "let"),t)
  | _ => none

def observation (id : String) : Reader ObjectResult := fun ts => do
  let t ← consume [.word id,.dot] (← assertion ts)
  match t with
  | .word "done" :: .comma :: .word b :: t => do
    let done ← bool b
    let (v,t) ← scalar (← consume [.word id,.dot,.word "value",.comma] (← assertion (← PrototypeGlobals.finish t)))
    return (⟨done,v⟩,← PrototypeGlobals.finish t)
  | .word "value" :: .comma :: t => do
    let (v,t) ← scalar t
    let .word b :: u ← consume [.word id,.dot,.word "done",.comma] (← assertion (← PrototypeGlobals.finish t)) | none
    return (⟨← bool b,v⟩,← PrototypeGlobals.finish u)
  | _ => none

def nextCall (name : String) := consume [.word name,.dot,.word "next",.lp,.rp,.semi]

def binding (s : Scope) : Reader (String × Scope)
  | .word x :: .eq :: t => do
    guard (s.mutableResults.contains x)
    return ((x,s),t)
  | t => do
    let ((x,writable),t) ← declaration t
    guard (distinct (x :: s.used))
    let mutableResults := if writable then x :: s.mutableResults else s.mutableResults
    return ((x,{s with used := x::s.used,mutableResults}),t)

def fieldTest (s : Scope) : Reader Command := fun ts => do
  let some src := s.source | none
  let t ← consume [.word src,.dot] (← assertion ts)
  match t with
  | .word "counter" :: .comma :: .number n :: t => return (.counter n,← PrototypeGlobals.finish t)
  | .word "closed" :: .comma :: .word b :: t => return (.closed (← bool b),← PrototypeGlobals.finish t)
  | _ => none

def cycle (s : Scope) : Reader Command := fun ts => do
  let .word item :: .word "of" :: t ← consume [.word "for",.lp,.word "const"] ts | none
  guard (distinct (item :: s.used))
  match t with
  | .lb :: t => do
    let (xs,.rp :: .lc :: t) ← arrayItems 12 t | none
    let ((id,_),t) ← declaration t
    guard (distinct (id :: item :: s.used))
    let t ← consume [.word id,.dot,.word "value",.comma,.word item]
      (← assertion (← nextCall s.helper t))
    let t ← consume [.word id,.dot,.word "done",.comma,.word "false"] (← assertion (← PrototypeGlobals.finish t))
    return (.every xs,← consume [.rc] (← PrototypeGlobals.finish t))
  | _ => do
    let t ← assertion (← consume [.word s.helper,.rp,.lc] t)
    let (v,t) ← scalar (← consume [.word item,.comma] t)
    return (.drain v,← consume [.rc] (← PrototypeGlobals.finish t))

def single (s : Scope) : Reader (Command × Scope)
  | .word "for" :: t => do
    let (cmd,t) ← cycle s (.word "for" :: t)
    return ((cmd,s),t)
  | .word "assert" :: t => do
    let (cmd,t) ← fieldTest s (.word "assert" :: t)
    return ((cmd,s),t)
  | t => do
    let ((x,s),t) ← binding s t
    let (v,t) ← observation x (← nextCall s.helper t)
    return ((.fields v,s),t)

def commands (s : Scope) : Nat → Reader (List Command × Scope)
  | _,[] => some (([],s),[])
  | _,.word "class" :: t => some (([],s),.word "class" :: t)
  | _,.word x :: .eq :: .lb :: t => some (([],s),.word x :: .eq :: .lb :: t)
  | n+1,t => do
    let ((v,next),t) ← single s t
    let ((vs,finalScope),u) ← commands next n t
    return ((v :: vs,finalScope),u)
  | _,_ => none

end JsProof.Test262.IteratorQuota

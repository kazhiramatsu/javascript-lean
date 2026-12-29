import Test262IteratorMethodPairRun

/-! Read an arbitrary bounded interleaving. The first two results
have distinct mutable bindings. Each subsequent assignment must
refer to one of those bindings and be checked immediately. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorMethodPair
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader scalar distinct)
open PrototypeGuards (consume lines bool)
open IteratorResultCopy (expect)

abbrev lexAll := IteratorAdapt.lexAll

structure Names where
  unwrap : String
  left : String
  right : String

def counterClass : Reader (String × Nat)
  | .word "class" :: .word cls :: t => do
    let .number n :: .semi :: t ← consume [.word "extends",.word "Iterator",.lc,.word "value",.eq] t
      | none
    let t ← consume [.word "next",.lp,.rp,.lc,.word "return",.lc,.word "done",.colon,.word "false",
      .comma,.word "value",.colon,.word "this",.dot,.word "value",.increment,.rc,.semi,.rc,.rc] t
    return ((cls,n),t)
  | _ => none

def identityFn : Reader String
  | .word "function" :: .word name :: .lp :: .word x :: .rp :: .lc :: .word "return" :: t => do
    guard (BoundInvocation.identifier x)
    return (name,← consume [.word x,.semi,.rc] t)
  | _ => none

def readResult (s : Names) (id : String) (t : Input) : Option (Request × Input) := do
  let .word receiver :: t ← consume [.eq,.word s.unwrap,.lp] t | none
  let which ← if receiver == s.left then some Which.left
    else if receiver == s.right then some Which.right else none
  let t ← consume [.dot,.word "next",.lp,.rp,.rp,.semi] t
  let .word b :: .rp :: .semi :: t ← expect id "done" t | none
  let (v,.rp :: .semi :: t) ← scalar (← expect id "value" t) | none
  return (⟨which,← bool b,v⟩,t)

def later (s : Names) (x y : String) : Nat → Input → Option (List Request)
  | _,[.rc,.rc] => some []
  | n+1,.word id :: t => do
    guard (id == x || id == y)
    let (r,t) ← readResult s id t
    return r :: (← later s x y n t)
  | _,_ => none

def decode (ts : Input) : Option Program := do
  let ((cls,n),t) ← counterClass ts
  let (fn,t) ← identityFn t
  let ((name,qs),t) ← IteratorLazy.declaration [cls,fn] t
  let (a,t) ← IteratorLazy.outer [cls,fn] name t
  let (b,.word "const" :: .word i :: .eq :: t) ← IteratorLazy.outer [a,cls,fn] name t | none
  let .word "const" :: .word l :: .eq :: t ← consume [.word "new",.word cls,.lp,.rp,.semi] t
    | none
  let .word "const" :: .word r :: .eq :: t ← consume [.word a,.lp,.word i,.rp,.semi] t | none
  let .word "let" :: .word x :: t ← consume [.word b,.lp,.word i,.rp,.semi] t | none
  let s := Names.mk fn l r
  let (first,.word "let" :: .word y :: t) ← readResult s x t | none
  guard (qs.length ≤ 5 && distinct [cls,fn,name,a,b,i,l,r,x,y])
  let (second,t) ← readResult s y t
  return ⟨n,qs,first :: second :: (← later s x y 10 t)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorMethodPair

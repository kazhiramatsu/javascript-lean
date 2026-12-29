import Test262IteratorJoinRead

/-!
Method, getter and return declarations are read separately.
A count test is restricted to exact small integers and the alternative
array step test admits strict equality only. The next getter can return
a method, mark a flag, or throw before producing any method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take datum label word)
open IteratorStream.Read (list)

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩::t => do guard (n ≤ 24);return (n,t)
  | _ => none

def push (t : Tokens) := do
  let (v,t) ← string (← take [.word "effects",.dot,.word "push",.lp] t)
  return (v,← take [.rp,.semi] t)

def converter (name : String) (t : Tokens) :=
  do func (← take [.lc,.word "toString",.colon] (← declaration name t))
def closing (t : Tokens) := do take [.semi] (← endObj (← take [.rc] t))

def coercible (t : Tokens) : Option (Conversion × Tokens) := do
  if let some u := converter "throwy" t then
    return (.raises,← closing (← raise u))
  if let some u := take [.word "var",.word "effects",.eq,.lb,.rb,.semi] t then
    let (marker,t) ← push (← converter "separator" u)
    let (v,t) ← string (← take [.word "return"] t)
    return (.logged marker v,← closing (← take [.semi] t))
  return (.absent,t)

def count := take [.word "var",.word "calledNextCount",.eq,.decimal 0,.semi]
def emptyFlag (x : String) := take [.word "var",.word x,.eq,.word "false",.semi]
def setFlag (x : String) := take [.word x,.eq,.word "true",.semi]
def literal (t : Tokens) := do take [.lc] (← declaration "it" t)
def counted := take [.word "++",.word "calledNextCount",.semi]
def done := take [.word "return",.lc,.word "done",.colon,.word "true",.comma,
  .word "value",.colon,.word "undefined",.rc,.semi]

def returns (allowed : String) (t : Tokens) : Option (Item × Tokens) := do
  let t ← take [.word "return",.lc,.word "done",.colon,.word "false",.comma,
    .word "value",.colon] t
  let (v,t) ← item allowed t
  return (v,← take [.rc,.semi] t)

def branch (n : Nat) (t : Tokens) : Option (Item × Tokens) := do
  let ⟨.equal true false,_,_⟩::t ← take [.word "if",.lp,.word "calledNextCount"] t | none
  let (x,t) ← returns "" (← take [.decimal n,.rp,.lc] t)
  return (x,← take [.rc,.word "else"] t)

def sequence (t : Tokens) : Option (Next × Tokens) := do
  let (marker,t) ← push (← take [.word "get",.word "next",.lp,.rp,.lc] t)
  let (x,t) ← branch 1 (← counted (← func (← take [.word "return"] t)))
  let (y,t) ← branch 2 t
  let t ← done (← take [.lc] t)
  return (.sequence marker x y,← take [.rc,.rc,.semi,.rc] t)

def method (t : Tokens) := do func (← take [.word "next",.colon] t)

def repeatValue (allowed : String) (t : Tokens) : Option (Next × Tokens) := do
  let t ← counted (← method t)
  let (n,t) ← nat (← take [.word "if",.lp,.word "calledNextCount",.word ">"] t)
  let t ← done (← take [.rp,.lc] t)
  let (v,t) ← returns allowed (← take [.rc] t)
  return (.count n v,← take [.rc] t)

def protocol (t : Tokens) : Option (Next × Tokens) := do
  if let some u := take [.word "get",.word "next",.lp,.rp,.lc] t then
    return (.getterError,← take [.rc] (← raise u))
  let t ← method t
  if let some u := raise t then return (.raises,← take [.rc] u)
  return (.invalid,← take [.word "return",.word "null",.semi,.rc] t)

def retFlag : Reader Finalizer := fun t => do
  if let some u := emptyFlag "gotReturn" t then return (.get,u)
  return (.call,← emptyFlag "calledReturn" t)

def finalizer (f : Finalizer) (t : Tokens) : Option Tokens := do
  let t ← match f with
    | .missing => some t
    | .get => do
      let t ← take [.comma,.word "get",.word "return",.lp,.rp,.lc] t
      take [.rc] (← setFlag "gotReturn" t)
    | .call => do
      let t ← func (← take [.comma,.word "return",.colon] t)
      take [.rc] (← setFlag "calledReturn" t)
  take [.semi] (← endObj t)

def source (cv : Conversion) (t : Tokens) : Option (Source × Tokens) := do
  if let .logged .. := cv then
    let (logic,t) ← sequence (← literal (← count t))
    return (⟨logic,.missing⟩,← finalizer .missing t)
  let gotNext := emptyFlag "gotNext" t
  let withCount := count t
  let (finish,t) ← retFlag (gotNext.getD (withCount.getD t))
  let t ← literal t
  let (logic,t) ← if gotNext.isSome then do
    let t ← setFlag "gotNext" (← take [.word "get",.word "next",.lp,.rp,.lc] t)
    some (Next.getter,← take [.rc] t)
  else if withCount.isSome then
    repeatValue (match cv with | .raises => "throwy" | _ => "") t
  else protocol t
  return (⟨logic,finish⟩,← finalizer finish t)
end Read
end JsProof.Test262.IteratorJoin

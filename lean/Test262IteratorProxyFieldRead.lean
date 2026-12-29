import Test262IteratorProxyFieldRun

/-! An empty for-of body drains the mapped iterator. The dynamic
comparison limit and initial counter are parsed independently of the
asserted log. No side effects may be added to the handler template. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyField
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)

abbrev lexAll := IteratorProxyMap.lexAll

def nextBody : Reader Nat := fun ts => do
  let .number n :: t ← consume [.lp,.rp,.lc,.word "if",.lp,.word "this",.dot,.word "value",
    .word "<"] ts | none
  guard (n ≤ 4)
  let t ← consume [.rp,.word "return",.lc,.word "done",.colon,.word "false",.comma,
    .word "value",.colon,.word "this",.dot,.word "value",.increment,.rc,.semi] t
  return (n,← consume [.word "return",.lc,.word "done",.colon,.word "true",.comma,
    .word "value",.colon,.word "undefined",.rc,.semi,.rc] t)

def source : Reader (Nat × Nat) := fun ts => do
  let t ← consume [.word "Object",.dot,.word "setPrototypeOf",.lp,.lc,.word "next",.colon,
    .word "function"] ts
  let (n,t) ← nextBody t
  let .number a :: t ← consume [.comma,.word "value",.colon] t | none
  guard (a ≤ 4)
  return ((a,n),← consume [.comma,.rc,.comma,.word "Iterator",.dot,.word "prototype",.rp,.semi] t)

def decode (ts : Input) : Option Program := do
  let (f,t) ← IteratorProxyMap.factory ts
  let (it,t) ← IteratorProxyMap.beginSource f t
  let ((a,n),t) ← source t
  let (px,t) ← IteratorProxyMap.wrapSource it f.name f.log t
  let ((id,none),t) ← IteratorProxyMap.mapped px t | none
  let .word x :: t ← consume [.word "for",.lp,.word "const"] t | none
  guard (distinct [it,f.name,f.log,px,id,x])
  let t ← consume [.word "of",.word id,.rp,.lc,.rc] t
  let ((sep,goal),[]) ← IteratorProxyMap.expectation f.log t | none
  return ⟨a,n,sep,goal⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorProxyField

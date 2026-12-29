import Test262IteratorFlatDelegateTerms

/-! The loop's result binding can shadow the final result binding.
The helper and expected-value references must still resolve in
their own scope. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFlatDelegate
open BoundInvocation (Input distinct scalar)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)

def decode (ts : Input) : Option Program := do
  let (it,t) ← IteratorMapped.declaration ts
  let (source,t) ← IteratorEager.literal t
  let (offsets,t) ← generator t
  let .word "for" :: .lp :: .word "const" :: .word binder :: .word "of" :: .lb :: t := t | none
  let (xs,.rp :: .lc :: t) ← IteratorEager.arrayItems 24 t | none
  let (result,t) ← observation it t
  guard (distinct [it,binder,result])
  let (active,.rc :: t) ← doneFlag result (← consume [.word binder] t) | none
  let (last,t) ← observation it t
  let (finalValue,t) ← scalar t
  let (finalDone,[]) ← doneFlag last t | none
  return ⟨source,offsets,xs,active,finalValue,finalDone⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && yieldLines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem restricted {ts p} (ok : parse ts = some p) : yieldLines ts = true := by
  unfold parse at ok
  obtain ⟨_,guarded,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact (Bool.and_eq_true_iff.mp (GeneratorMeta.guarded guarded)).2

end JsProof.Test262.IteratorFlatDelegate

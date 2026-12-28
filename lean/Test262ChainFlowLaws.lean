import Test262ChainFlowRealm

/-!
The grouping boundary is observable. It keeps the this binding for a method but ends suppression of arguments when the callee is absent. A nested optional access uses the resulting undefined as a property key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def style (access call group : Bool) : List Part :=
  .next access (.index (.field "b")) ::
  (if group then [.group] else []) ++
  [.next call (.apply .empty),.next false (.index (.field "c"))]

set_option maxHeartbeats 1600000 in
theorem this_receiver (access call group : Bool) (v : V) :
    run ops (receiverHeap v) (.value (.object 5)) (style access call group) =
      some (.normal v,record (receiverHeap v) (.call 3 (.object 5) [])) := by
  cases access <;> cases call <;> cases group <;> rfl

theorem no_increment (n : Nat) (k : Action Index Args) {ls : List Part}
    (openChain : continuous ls = true) :
    run ops (skippedHeap n) (.value .undef) (.next true k::ls) =
      some (.normal .undef,skippedHeap n) :=
  skipped (v := .undef) rfl rfl k openChain

def longTail : List Part :=
  [.next false (.index (.field "c")),.next false (.apply .increment),
   .next false (.index (.field "d"))]

theorem suppressed (h : World) :
    run ops h (.value .undef) (.next true (.index (.field "b"))::longTail) =
      some (.normal .undef,h) :=
  skipped (v := .undef) rfl rfl _ rfl

theorem grouped_error (h : World) :
    run ops h (.value .undef) (.next true (.index (.field "b"))::.group::longTail) =
      some (.typeError,h) := rfl

theorem attempted (h t : World) (v : V) (ok : increment h = some (.normal v,t)) :
    run ops h (.value .undef) [.next true (.index (.field "b")),.group,
      .next false (.apply .increment)] = some (.typeError,t) := by
  change chain (chain (chain (increment h) _) _) _ = _
  rw [ok]
  rfl

theorem nested_undefined (k n m : Nat) (h : World)
    (ok : computedHeap k n m = some h) :
    run ops h (.value (.object 4)) [.next true (.index (.nested (.name "a") "b"))] =
      some (.normal (num n),record h (.computed "b")) := by
  cases ok
  rfl

end JsProof.Test262.ChainFlow

import Test262DynamicFunctionControl

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open JsProof.Test262.Runtime (Tokens)

def names (p : Program) := p.variableName :: (p.definitions.map Prod.fst ++ p.hoisted)

def hasClaim (p : Program) : Bool :=
  match p.outcome with
  | .normal => !p.checks.isEmpty
  | _ => true

def parse (ts : Tokens) : Option Program := do
  guard (gaps ts)
  let (env,rest) ← definitions 32 (ts.map Runtime.Token.lexeme)
  let ((fn,mk,guarded),more) ← creation rest
  let (qs,late) ← assertions fn 32 more
  let p : Program := ⟨env,fn,mk,guarded,qs,late⟩
  guard (BoundInvocation.distinct (names p) && hasClaim p)
  return p

theorem scoping {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    gaps ts = true ∧ BoundInvocation.distinct (names p) = true ∧ hasClaim p = true := by
  unfold parse at ok
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,next⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨⟨⟨_,_,_⟩,_⟩,_,rest⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨⟨_,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
  obtain ⟨valid,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨safe,Bool.and_eq_true_iff.mp valid⟩

def lexAll := FunctionGate.lexAll

end JsProof.Test262.DynamicFunction

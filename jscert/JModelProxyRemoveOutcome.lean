import JModelProxyRemoveActions

/-! The delete operator in strict mode cannot observe a normal false.
Reflection always returns the internal bit. A strict rejection witnesses
the same false bit and the heap after the completed operation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelete
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num)
open Test262.ProxyForward (inert trapId targetId handlerId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyRemove (Section Model Action Expect ops Removed accept)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {mode : Bool} {want : Expect} {xs ys : List Action}
open Objects.Deletion (enforce)

def Case (strict : Bool) (b : Bool) : Expect → Prop
  | .operator expected => b = expected ∧ (b = false → strict = false)
  | .reflect expected => b = expected
  | .strictError => b = false

theorem verdict (mode : Bool) (want : Expect) (b : Bool) :
    accept mode want b = true ↔ Case mode b want := by
  cases want with
  | operator expected =>
    cases mode <;> cases b <;> cases expected <;> rw [Case] <;> decide
  | reflect expected => cases mode <;> cases b <;> cases expected <;> rw [Case] <;> decide
  | strictError => cases mode <;> cases b <;> rw [Case] <;> decide

def Visit (s : Section) (mode : Bool) (h : Heap Memory) (k : Key)
    (want : Expect) (t : Heap Memory) :=
  ∃ b, arrival s k h b t ∧ Case mode b want ∧
    enforce (want.strict mode) (.normal b,t) = (want.value,t)

theorem visit :
    Runs machine (action s mode (.delete k want)) h () t ↔ Visit s mode h k want t := by
  rw [action,ProxyCommit.expect_iff]
  constructor
  · rintro ⟨b,run,ok⟩
    exact ⟨b,(reaches b).mp (stage.mp run),(verdict _ _ _).mp ok,(enforced _ _ _ _).mp ok⟩
  · rintro ⟨b,run,caseOK,_⟩
    exact ⟨b,stage.mpr ((reaches b).mpr run),(verdict _ _ _).mpr caseOK⟩

theorem no_traps {v : Heap Memory} {b : Bool} (outer : s.nested = true)
    (first : (ops s.model).erase h Test262.ProxyForward.outerOwner = some (.normal none,u))
    (second : (ops s.model).erase u handlerId = some (.normal none,v)) :
    arrival s k h b t ↔ Objects.Deletion.Removed v targetId k (.normal b,t) :=
  (reaches b).symm.trans ((removed b).trans
    (Test262.ProxyRemove.remove_iff.symm.trans (Test262.ProxyRemove.fallback outer first second)))

end JsProof.JSCert.Registered.ProxyDelete

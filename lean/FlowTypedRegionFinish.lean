import FlowDataViewEvents
import ObjectTypedRegionLaws

/-!
Read the buffer capacity in the state after the conversions. Compute
an explicit or tracking extent only on the live branch. The result
retains the failure stage as well as the last state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRegionComposition
open Objects TypedArrays Region Flow.Linear
open DataViewFlow (Trace)
open DataViews (Error)
variable {S : Type} {p : Input S} {s t u : S} {i : ObjectId} {start n : Nat}
  {count : Option Nat} {w : Witness} {out : Except Fault Witness}


abbrev Answer := Except Fault Witness

def validateSpan (p : Input S) (i : ObjectId) (start : Nat) (n : Option Nat)
    (bytes : Nat) : Code S Answer :=
  match extent p.element p.fixed start bytes n with
  | .error reason => .done (.error reason)
  | .ok length => .done (.ok ⟨i,⟨p.element,p.buffer,start,length⟩,.live bytes⟩)

def observe (p : Input S) (i : ObjectId) (start : Nat) (n : Option Nat) : Code S Answer :=
  .read fun s => match p.observe s with
  | .detached => .done (.error .detached)
  | .live bytes => validateSpan p i start n bytes

theorem observe_eq (p : Input S) (i start : Nat) (n : Option Nat) (s : S) :
    effect (observe p i start n) s = some (finish p i start n s) := by
  rw [observe,effect,finish]
  cases p.observe s with
  | detached => rfl
  | live len =>
    dsimp only
    rw [validateSpan]
    cases extent p.element p.fixed start len n <;> rfl

theorem observe_iff :
    Trace (observe p i start count) s out t ↔ Checked p i start count s (out,t) := by
  rw [Trace,trace_iff,observe_eq,Option.some.injEq,finish_iff]

end JsProof.Test262.TypedRegionComposition

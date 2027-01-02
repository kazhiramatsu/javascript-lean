import FlowGlobalPrimitiveBinding
import Test262GlobalIdentity

/-!
Ordinary assignment and finally on an arbitrary heap. The cleanup
receives the heap after the protected action. Normal cleanup preserves
the original completion, while an abrupt cleanup replaces it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
abbrev Script := GlobalIdentity.Program
abbrev Action (S : Type) := Code (Heap S) (Objects.Completion V)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

def assign (call : Calls S) (strict : Bool) (i : ObjectId) (k : Key) (v : V) : Action S :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i k v (.object i) 1).bind fun status =>
    .read fun h => .done (GlobalPrimitive.finish strict v (status,h)).1

theorem assigned {e c : Bool} (saved : Wrote w i k v e c u) (call : Calls S) (strict : Bool) :
    effect (assign call strict i k v) w = some (.normal v,u) := by
  have set : Trace (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i k v (.object i) 1)
      w (.normal true) u :=
    Flow.VM.execution_iff.mpr ((Flow.OrdinaryAccess.set_iff (AnnexIteration.models call) ..).mpr
      (Objects.set_iff.mp (saved.write call)))
  rw [assign,sequence,trace_iff.mp set]; cases strict <;> rfl

theorem same_write {e c : Bool} {z : Heap S} (a : Wrote w i k v e c u)
    (b : Wrote w i k v e c z) : u = z :=
  let no : Calls S := fun _ _ _ h => (.typeError,h)
  (Prod.mk.inj ((a.write no).deterministic (b.write no))).2

theorem read_at {a b c : Bool} (location : Own w i k v a b c) (call : Calls S) :
    effect (read call i k 1) w = some (v,w) :=
  trace_iff.mp (read_iff.mpr (location.load call))

def cleanup (body last : Action S) : Action S :=
  body.bind fun prior => last.bind fun final =>
    .read fun h => .done (GlobalIdentity.finalize prior (final,h)).1

theorem cleanup_iff {body last : Action S} :
    Trace (cleanup body last) w out u ↔
      ∃ prior mid final, Trace body w prior mid ∧ Trace last mid final u ∧
        GlobalIdentity.finalize prior (final,u) = (out,u) := by
  rw [cleanup,bind_iff]
  constructor
  · rintro ⟨prior,mid,first,rest⟩
    obtain ⟨final,t,ran,done⟩ := bind_iff.mp rest
    rw [Trace,trace_iff,effect,effect,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨eq,rfl⟩ := done
    refine ⟨_,_,_,first,ran,?_⟩
    cases final <;> rw [←eq] <;> rfl
  · rintro ⟨a,s,b,first,second,eq⟩
    refine ⟨_,_,first,bind_iff.mpr ⟨_,_,second,?_⟩⟩
    rw [Trace,trace_iff,effect,effect,eq]

end JsProof.Test262.GlobalIdentityComposition

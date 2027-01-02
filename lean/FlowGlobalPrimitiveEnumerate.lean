import FlowGlobalPrimitiveBinding

/-!
Use the visibility loop on the projected global. The first phase
declares prop. Every emitted key assigns it and then reloads it for the
comparison. Keep all emitted keys to recover the final read witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

open GlobalPrimitive (loopVar Iterated)
open GlobalVisibilityComposition (visit model)

def enumerate (call : Hook) (x : Reserved) (fuel : Nat) : Code Store (List Text) :=
  (create .prop).bind fun _ =>
    Flow.ForInLoop.walk (visit call loopVar 0 [ascii x.word]) fuel (Objects.ForIn.start 0)

theorem enumerate_iff {ks : List Text} :
    (∃ n, Trace (enumerate call x n) (root x) ks t) ↔ Iterated x ks t := by
  have prepared := store_trace.mpr (created x .prop false)
  constructor
  · rintro ⟨n,ran⟩
    obtain ⟨mid,setup,visited⟩ := then_iff.mp ran
    have eq := (AnnexEvalComposition.unique setup prepared).2
    subst mid
    have walk := (Flow.ForInLoop.completed_iff (model call loopVar 0 [ascii x.word])
      (h:=declare x .prop) (c:=Objects.ForIn.start 0) (ks:=ks) (t:=t)).mp ⟨n,visited⟩
    obtain ⟨_,_,proof⟩ := GlobalPrimitive.enumerated x
    obtain ⟨rfl,rfl⟩ := walk.deterministic proof.1.1
    exact proof
  · intro wk
    obtain ⟨n,visited⟩ :=
      (Flow.ForInLoop.completed_iff (model call loopVar 0 [ascii x.word])).mpr wk.1.1
    exact ⟨n,then_iff.mpr ⟨_,prepared,visited⟩⟩

def hidden (call : Hook) (x : Reserved) (fuel : Nat) : Code Store Unit :=
  (enumerate call x fuel).bind fun _ => .done ()

theorem hidden_iff :
    (∃ n, Trace (hidden call x n) (root x) () t) ↔ ∃ ks, Iterated x ks t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨ks,q,walk,last⟩ := bind_iff.mp run
    obtain ⟨_,rfl⟩ := done_iff.mp last
    exact ⟨ks,(enumerate_iff (call:=call)).mp ⟨n,walk⟩⟩
  · rintro ⟨ks,iter⟩
    obtain ⟨n,ran⟩ := (enumerate_iff (call:=call)).mpr iter
    exact ⟨n,bind_iff.mpr ⟨_,_,ran,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.GlobalPrimitiveComposition

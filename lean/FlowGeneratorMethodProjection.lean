import FlowPlan

/-!
Prove a postcondition at each recursive request. A caller reasons about
its continuation under the supplied postcondition. The proof uses only
finite executions and places no bound on their depth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.RequestProof

variable {W Q R A : Type}

def Spec (post : Q → W → R → W → Prop) : Plan W Q R A → W → A → W → Prop
  | .done v,s,a,t => v = a ∧ s = t
  | .blocked _,_,_,_ => False
  | .read f,s,a,t => Spec post (f s) s a t
  | .write u x,_,a,t => Spec post x u a t
  | .request q k,s,a,t => ∃ r u, post q s r u ∧ Spec post (k r) u a t

variable {e : Expansion W Q R} {post : Q → W → R → W → Prop}
  {x : Plan W Q R A} {s t : W} {a : A}

theorem project (law : ∀ q s r t, Spec post (e q) s r t → post q s r t)
    (run : Runs (plain e) x s a t) : Spec post x s a t := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | read _ ih | write _ ih => exact ih
  | request _ _ _ first rest => exact ⟨_,_,law _ _ _ _ first,rest⟩

theorem send {q : Q} {r : R}
    (law : ∀ q s r t, Spec post (e q) s r t → post q s r t)
    (run : Runs (plain e) (.send q) s r t) : post q s r t :=
  law _ _ _ _ (project law (Runs.send_iff.mp run).2)

end JsProof.Flow.RequestProof

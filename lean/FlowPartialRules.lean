import FlowPartialCalls
import FlowRules

/-!
Small local proof rules. A prefix evaluated with every request refused
has no hidden calls, and may be discharged by an ordinary Runs derivation.
For the remaining requests use the summary chosen for all declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Partial

variable {W Q R A B : Type} {m : System W Q R} {a : Summary W Q R}
  {p : Plan W Q R A} {post : Post W A} {s t : W} {v : A}

def silent (e : Expansion W Q R) : System W Q R := ⟨e,fun _ _ => False⟩

theorem Local.silent_iff {e : Expansion W Q R} (ran : Runs (silent e) p s v t) :
    Local m a p post s ↔ post v t := by
  induction ran with
  | done => rfl
  | read _ ih | write _ ih => exact ih
  | request no => exact False.elim no

theorem Local.read {f : W → Plan W Q R A} :
    Local m a (.read f) post s ↔ Local m a (f s) post s := Iff.rfl

theorem Local.write : Local m a (.write t p) post s ↔ Local m a p post t := Iff.rfl

theorem Local.next {q : Q} {f : R → Plan W Q R A} {answer : Post W R}
    (sent : Local m a (.send q) answer s)
    (after : ∀ r u, answer r u → Local m a (f r) post u) :
    Local m a (.request q f) post s :=
  ⟨sent.1,sent.2.1,fun r t result => after r t (sent.2.2 r t result)⟩

theorem Local.send_iff {q : Q} {after : Post W R} :
    Local m a (.send q) after s ↔
      m.permit q s ∧ a.pre q s ∧ ∀ r t, a.post q s r t → after r t := Iff.rfl

theorem Local.statement {sys : Machine} {inv : Invariant} {program : Module}
    {stmt : Stmt} {rest : List Stmt} {goal : Post World Reply} {fromState toState : World}
    (step : Runs (silent (expand program)) (exec program stmt) fromState (.ok ()) toState)
    (tail : Local sys inv (Act.finishCall (execList program rest)) goal toState) :
    Local sys inv (Act.finishCall (execList program (stmt :: rest))) goal fromState := by
  rw [execList,Act.finishCall,bind_iff,Act.bind,bind_iff,silent_iff step]
  exact bind_iff.mp tail

end JsProof.Flow.Partial

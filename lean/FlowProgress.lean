import FlowResult
import FlowMachine

/-!
Running out of fuel is inconclusive. An actual infinite path has a
different witness. Every finite evaluator failure has a first unsupported
instruction in the stack machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.VM

variable {W Q R A B : Type} {e : Expansion W Q R} {x : Plan W Q R B}
    {n : Nat} {s : W} {reason : String} {c d : Config W Q R A}

theorem blocked_trace (h : run e n x s = .blocked reason) (k : Stack W Q R A B) :
    ∃ bad, Trace e (.active x s k) bad ∧ step e bad = .unsupported reason := by
  induction n generalizing B x s with
  | zero => cases h
  | succ n ih =>
    cases x with
    | blocked why => cases h; exact ⟨_,.refl,rfl⟩
    | done => cases h
    | read f =>
      obtain ⟨bad,t,err⟩ := ih (x := f s) h k
      exact ⟨bad,.next rfl t,err⟩
    | write u y =>
      obtain ⟨bad,t,err⟩ := ih (x := y) (s := u) h k
      exact ⟨bad,.next rfl t,err⟩
    | request q f =>
      rw [run] at h
      cases first : run e n (e q) s with
      | exhausted => rw [first] at h; cases h
      | blocked why =>
        rw [first] at h
        cases h
        obtain ⟨bad,t,err⟩ := ih first (.push f k)
        exact ⟨bad,.next rfl t,err⟩
      | done r u =>
        rw [first] at h
        obtain ⟨bad,t,err⟩ := ih (x := f r) (s := u) h k
        have ran : Runs (plain e) (e q) s r u := run_sound (m := plain e) first
        exact ⟨bad,.next rfl ((forward ran (.push f k)).trans (.next rfl t)),err⟩

theorem Spins.exhausted (h : Spins e (start x s)) (budget : Nat) :
    run e budget x s = .exhausted := by
  cases attempt : run e budget x s with
  | exhausted => rfl
  | done a t => exact False.elim (h.no_result (run_sound (m := plain e) attempt))
  | blocked why =>
    obtain ⟨bad,path,err⟩ := blocked_trace attempt .empty
    exact False.elim (h.no_error path why err)

theorem Spins.before (tail : Spins e d) (prior : Trace e c d) : Spins e c := by
  refine ⟨fun u => Trace e u d ∨ Spins e u,.inl prior,?_⟩
  rintro u (tr|spin)
  · cases tr with
    | refl =>
      obtain ⟨w,h,hw⟩ := tail.step_next
      exact ⟨w,h,.inr hw⟩
    | next h path => exact ⟨_,h,.inl path⟩
  · obtain ⟨w,h,hw⟩ := spin.step_next
    exact ⟨w,h,.inr hw⟩

/-- Each recurrence must include a real transition. A reflexive trace
alone cannot turn a terminating program into a divergence proof. -/
theorem recurring (region : Config W Q R A → Prop) (initial : region c)
    (again : ∀ u, region u → ∃ v w, step e u = .more v ∧ Trace e v w ∧ region w) :
    Spins e c := by
  refine ⟨fun u => ∃ v, Trace e u v ∧ region v,⟨_,.refl,initial⟩,?_⟩
  rintro _ ⟨u,trace,hit⟩
  cases trace with
  | refl =>
    obtain ⟨v,w,h,rest,next⟩ := again _ hit
    exact ⟨v,h,w,rest,next⟩
  | next h rest => exact ⟨_,h,_,rest,hit⟩

def forever : Request := .iterate (.lit (flag true)) (.block []) none

/-- A loop with an empty body pushes and pops a lexical scope each
iteration. Arbitrarily many iterations leave it ready to run again. -/
theorem empty_loop (m : Module) (s : World) (k : Stack World Request Reply A Reply) :
    Spins (expand m) (.active (.send forever) s k) := by
  apply recurring (fun u => ∃ tail : Stack World Request Reply A Reply,
    u = .active (.send forever) s tail) ⟨k,rfl⟩
  rintro _ ⟨tail,rfl⟩
  refine ⟨.active (expand m forever) s (.push .done tail),_,rfl,?_,
    ⟨.push .done tail,rfl⟩⟩
  exact .next rfl (.next rfl (.next rfl (.next rfl .refl)))

theorem pending_loop (m : Module) (s : World) (f : Reply → Plan World Request Reply B)
    (k : Stack World Request Reply A B) :
    Spins (expand m) (.active (.request forever f) s k) := by
  apply Spins.before (empty_loop m s (.push f k))
  exact .next rfl (.next rfl (.next rfl (.next rfl (.next rfl .refl))))

def infiniteModule : Module :=
  [⟨"loop",[],true,[.loop (.lit (flag true)) (.block [])]⟩]

theorem infinite_program :
    Spins (expand infiniteModule)
      (start (call infiniteModule "loop" []) (Module.initial infiniteModule)) := by
  apply Spins.before (pending_loop infiniteModule _ _ _)
  exact .next rfl (.next rfl (.next rfl .refl))

theorem infinite_no_budget (n : Nat) : execute infiniteModule n "loop" [] = .exhausted :=
  infinite_program.exhausted n

end JsProof.Flow.VM

namespace JsProof.Flow
open VM

theorem CorrectCall.progress {m cs id s r args c} (correct : CorrectCall m cs id s r args c) :
    ∃ out t, c.ensures s r args out t ∧
      ∀ d, VM.Trace (expand m) (VM.start (Plan.send (.invoke id r args)) s) d →
        VM.step (expand m) d = .stopped out t ∨ ∃ u, VM.step (expand m) d = .more u ∧
          VM.Trace (expand m) u (VM.start (.done out) t) := by
  obtain ⟨out,t,ok,iff⟩ := correct.unique
  have finishes := (VM.execution_iff (e := expand m)).mpr ((iff out t).mpr ⟨rfl,rfl⟩)
  exact ⟨out,t,ok,fun _ seen => seen.progress finishes⟩

end JsProof.Flow

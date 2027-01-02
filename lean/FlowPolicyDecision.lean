import FlowGate

/-!
A policy check can be made constructive on a finite execution and
even on a finite prefix of a diverging execution. Every denied site
on such a prefix implies a first denial, possibly at an earlier call.
All decisions below require a proof that the Boolean test agrees with
the logical policy. An exhausted inspection is never evidence of denial.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Conditions.Policy

variable {W Q R A : Type} {sys : System W Q R} {p : Plan W Q R A}
  {s t u : W} {a : A} {q : Q} {allow : Q → W → Bool}

def Denied (sys : System W Q R) (p : Plan W Q R A) (s : W) :=
  ∃ request world, Fails sys p s (.denied request world)

theorem permission (same : Agrees sys allow) (req : Q) (w : W) :
    sys.permit req w ∨ ¬ sys.permit req w := by
  cases test : allow req w with
  | true => exact .inl ((same req w).mp test)
  | false => exact .inr fun yes => Bool.false_ne_true (test.symm.trans ((same req w).mpr yes))

theorem enforce_or_deny (same : Agrees sys allow) (ran : Runs (plain sys.expand) p s a t) :
    Runs sys p s a t ∨ Denied sys p s := by
  induction ran with
  | done => exact .inl .done
  | read _ ih =>
    rcases ih with ok | ⟨req,w,bad⟩
    · exact .inl (.read ok)
    · exact .inr ⟨req,w,.read bad⟩
  | write _ ih =>
    rcases ih with ok | ⟨req,w,bad⟩
    · exact .inl (.write ok)
    · exact .inr ⟨req,w,.write bad⟩
  | @request req w _ _ _ _ _ _ _ _ _ left right =>
    rcases permission same req w with ok | bad
    · rcases left with first | ⟨req,w,bad⟩
      · rcases right with rest | ⟨req,w,bad⟩
        · exact .inl (.request ok first rest)
        · exact .inr ⟨req,w,.after ok first bad⟩
      · exact .inr ⟨req,w,.inside ok bad⟩
    · exact .inr ⟨_,_,.denied bad⟩

theorem visit_denied (same : Agrees sys allow)
    (site : Visits sys.expand p s q u) (no : ¬sys.permit q u) :
    Denied sys p s := by
  induction site with
  | here => exact ⟨_,_,.denied no⟩
  | read _ ih =>
    obtain ⟨req,w,bad⟩ := ih no
    exact ⟨req,w,.read bad⟩
  | write _ ih =>
    obtain ⟨req,w,bad⟩ := ih no
    exact ⟨req,w,.write bad⟩
  | @inside req w _ _ _ _ _ ih =>
    rcases permission same req w with ok | bad
    · obtain ⟨target,v,hit⟩ := ih no
      exact ⟨target,v,.inside ok hit⟩
    · exact ⟨_,_,.denied bad⟩
  | @after req w _ _ _ _ _ _ ran _ ih =>
    rcases permission same req w with ok | bad
    · rcases enforce_or_deny same ran with first | ⟨target,v,hit⟩
      · obtain ⟨target,v,hit⟩ := ih no
        exact ⟨target,v,.after ok first hit⟩
      · exact ⟨target,v,.inside ok hit⟩
    · exact ⟨_,_,.denied bad⟩

theorem denied_iff (same : Agrees sys allow) :
    Denied sys p s ↔ ∃ q u, Visits sys.expand p s q u ∧ ¬sys.permit q u :=
  ⟨fun ⟨q,u,bad⟩ => ⟨q,u,bad.reached⟩,fun ⟨_,_,site,no⟩ => visit_denied same site no⟩

theorem refused_iff (same : Agrees sys allow) (ran : Runs (plain sys.expand) p s a t) :
    Denied sys p s ↔ ¬ Runs sys p s a t := by
  refine ⟨fun ⟨_,_,bad⟩ => bad.no_run,fun no => ?_⟩
  exact (enforce_or_deny same ran).resolve_left no

theorem first (same : Agrees sys allow) :
    Denied sys p s ↔ ∃ q u d, ∀ n ≥ d, inspect sys.expand allow n p s = .failed (.denied q u) := by
  refine ⟨fun ⟨q,u,bad⟩ => ⟨q,u,failed_eventually same bad⟩,?_⟩
  rintro ⟨q,u,d,hit⟩
  exact ⟨q,u,inspected_as same (hit d (Nat.le_refl _))⟩

theorem unique {v : W} {r : Q} {i j : Nat} (same : Agrees sys allow)
    (left : inspect sys.expand allow i p s = .failed (.denied q u))
    (right : inspect sys.expand allow j p s = .failed (.denied r v)) : q = r ∧ u = v := by
  have one : Fails sys p s (.denied q u) := inspected_as same left
  have two : Fails sys p s (.denied r v) := inspected_as same right
  cases one.unique two
  exact ⟨rfl,rfl⟩

theorem violated_iff {m : Module} {gs : List Gate} {id : Nat} {start : World}
    {r : Val} {args : List Val} {c : Contract} :
    violation m (gs.map Gate.spec) id start r args c .precondition ↔
      ∃ q u d, ∀ n ≥ d,
        inspect (Flow.expand m) (Gate.allow m gs) n (entryCall id r args) start =
          .failed (.denied q u) :=
  (denied_iff (Gate.agrees m gs)).symm.trans (first (Gate.agrees m gs))

end JsProof.Flow.Conditions.Policy

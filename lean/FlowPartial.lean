import FlowRequestInvariant
import FlowCounterexample

/-!
Partial correctness with prefix safety. Every actual request must satisfy
its policy, even in an execution which never returns. A missing semantics
rule is a finite fault and cannot discharge an obligation by divergence.

A summary is shared by all recursive invocations. Its postcondition is
relative to the world on entry, so callers can relate effects across
requests. Local checking only traverses the given plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Flow

open Conditions

variable {W Q R A B : Type} {e : Expansion W Q R} {p : Plan W Q R A}
  {s t u : W} {q : Q} {fault : Fault W Q} {post : Post W A} {m : System W Q R}

theorem Visits.lift_fault (site : Visits e p s q t) (bad : Fails (plain e) (e q) t fault) :
    Fails (plain e) p s fault := by
  induction site with
  | read _ ih => exact .read (ih bad)
  | write _ ih => exact .write (ih bad)
  | here => exact .inside trivial bad
  | inside _ ih => exact .inside trivial (ih bad)
  | after ran _ ih => exact .after trivial ran (ih bad)

namespace Partial

structure Summary (W Q R : Type) where
  pre : Q → W → Prop
  post : Q → W → Post W R

def Local (m : System W Q R) (a : Summary W Q R) :
    Plan W Q R A → Post W A → W → Prop
  | .done v, post, s => post v s
  | .blocked _, _, _ => False
  | .read f, post, s => Local m a (f s) post s
  | .write t next, post, _ => Local m a next post t
  | .request q k, post, s => m.permit q s ∧ a.pre q s ∧
      ∀ r t, a.post q s r t → Local m a (k r) post t

def Closed (m : System W Q R) (a : Summary W Q R) :=
  ∀ q s, a.pre q s → Local m a (m.expand q) (a.post q s) s

structure Valid (m : System W Q R) (p : Plan W Q R A) (post : Post W A) (s : W) : Prop where
  policy : RequestInvariant.Safe m.expand m.permit p s
  supported : ∀ f, ¬ Fails (plain m.expand) p s f
  result : ∀ x t, Runs (plain m.expand) p s x t → post x t

variable {a : Summary W Q R} {x : A}

theorem Local.result (closed : Closed m a) (ok : Local m a p post s)
    (ran : Runs (plain m.expand) p s x t) : post x t := by
  induction ran with
  | done => exact ok
  | read _ ih | write _ ih => exact ih ok
  | request _ _ _ first rest =>
    exact rest (ok.2.2 _ _ (first (closed _ _ ok.2.1)))

theorem Local.policy (closed : Closed m a) (ok : Local m a p post s) :
    RequestInvariant.Safe m.expand m.permit p s := by
  intro q u hit
  induction hit with
  | read _ ih | write _ ih => exact ih ok
  | here => exact ok.1
  | inside _ ih => exact ih (closed _ _ ok.2.1)
  | after ran _ ih =>
    exact ih (ok.2.2 _ _ (result closed (closed _ _ ok.2.1) ran))

theorem Local.supported (closed : Closed m a) (ok : Local m a p post s) :
    ∀ f, ¬ Fails (plain m.expand) p s f := by
  intro f bad
  induction bad with
  | unsupported => exact ok
  | read _ ih | write _ ih => exact ih ok
  | denied no => exact no trivial
  | inside _ _ ih => exact ih (closed _ _ ok.2.1)
  | after _ ran _ ih =>
    exact ih (ok.2.2 _ _ (result closed (closed _ _ ok.2.1) ran))

theorem sound (closed : Closed m a) (ok : Local m a p post s) : Valid m p post s :=
  ⟨ok.policy closed,ok.supported closed,fun _ _ ran => ok.result closed ran⟩

/-- The exact summary for a root plan. Its logical definition does not
provide a decision procedure for discovering a suitable summary. -/
def exactSummary (e : Expansion W Q R) (root : Plan W Q R B) (start : W) :
    Summary W Q R :=
  ⟨Visits e root start,fun q => Runs (plain e) (e q)⟩

theorem Valid.local_exact {root : Plan W Q R B} {start : W} (ok : Valid m p post s)
    (cover : ∀ q t, Visits m.expand p s q t → Visits m.expand root start q t) :
    Local m (exactSummary m.expand root start) p post s := by
  induction p generalizing s with
  | done => exact ok.result _ _ .done
  | blocked => exact ok.supported _ .unsupported
  | read f ih =>
    exact ih s ⟨fun _ _ hit => ok.policy _ _ (.read hit),
      fun _ bad => ok.supported _ (.read bad),fun _ _ ran => ok.result _ _ (.read ran)⟩
      (fun _ _ hit => cover _ _ (.read hit))
  | write _ _ ih =>
    exact ih ⟨fun _ _ hit => ok.policy _ _ (.write hit),
      fun _ bad => ok.supported _ (.write bad),fun _ _ ran => ok.result _ _ (.write ran)⟩
      (fun _ _ hit => cover _ _ (.write hit))
  | request q k ih =>
    refine ⟨ok.policy _ _ .here,cover _ _ .here,?_⟩
    intro r u ran
    exact ih r ⟨fun _ _ hit => ok.policy _ _ (.after ran hit),
      fun _ bad => ok.supported _ (.after trivial ran bad),
      fun _ _ rest => ok.result _ _ (.request trivial ran rest)⟩
      (fun _ _ hit => cover _ _ (.after ran hit))

theorem Valid.descend (ok : Valid m p post s) (hit : Visits m.expand p s q t) :
    Valid m (m.expand q) (Runs (plain m.expand) (m.expand q) t) t :=
  ⟨fun _ _ site => ok.policy _ _ (hit.descend site),
    fun _ bad => ok.supported _ (hit.lift_fault bad),fun _ _ ran => ran⟩

theorem complete (ok : Valid m p post s) :
    Closed m (exactSummary m.expand p s) ∧ Local m (exactSummary m.expand p s) p post s :=
  ⟨fun _ _ hit => (ok.descend hit).local_exact (fun _ _ site => Visits.descend hit site),
    ok.local_exact (fun _ _ site => site)⟩

theorem valid_iff : Valid m p post s ↔ ∃ a, Closed m a ∧ Local m a p post s :=
  ⟨fun ok => ⟨_,complete ok⟩,fun ⟨_,closed,ok⟩ => sound closed ok⟩

theorem total_iff : wp m p post s ↔
    Valid m p post s ∧ ∃ x t, Runs (plain m.expand) p s x t := by
  constructor
  · rintro ⟨x,t,ran,good⟩
    refine ⟨⟨ran.authorized,fun _ bad => bad.no_run ran.erase,?_⟩,x,t,ran.erase⟩
    intro y u other
    obtain ⟨rfl,rfl⟩ := ran.erase.deterministic other
    exact good
  · rintro ⟨ok,x,t,ran⟩
    exact ⟨x,t,Runs.policy_iff.mpr ⟨ran,ok.policy⟩,ok.result _ _ ran⟩

end Partial
end JsProof.Flow

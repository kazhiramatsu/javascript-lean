import FlowVisitSequence

/-!
A local proof rule for a policy on requests. It inspects each direct
request and permits the continuation only at an actual return. It
supports mutual recursion without a termination assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow

variable {W Q R A B : Type} {e : Expansion W Q R} {p : Plan W Q R A}
  {s t u : W} {q v : Q} {holds : Q → W → Prop}

theorem Visits.descend (outer : Visits e p s q t) (inner : Visits e (e q) t v u) :
    Visits e p s v u := by
  induction outer with
  | read _ ih => exact .read (ih inner)
  | write _ ih => exact .write (ih inner)
  | here => exact .inside inner
  | inside _ ih => exact .inside (ih inner)
  | after ran _ ih => exact .after ran (ih inner)

namespace RequestInvariant

def localCalls (e : Expansion W Q R) (holds : Q → W → Prop) :
    Plan W Q R A → W → Prop
  | .done _, _ | .blocked _, _ => True
  | .read f, s => localCalls e holds (f s) s
  | .write t p, _ => localCalls e holds p t
  | .request q k, s => holds q s ∧
      ∀ r t, Runs (plain e) (e q) s r t → localCalls e holds (k r) t

def Closed (e : Expansion W Q R) (holds : Q → W → Prop) :=
  ∀ q s, holds q s → localCalls e holds (e q) s

def Safe (e : Expansion W Q R) (holds : Q → W → Prop) (p : Plan W Q R A) (s : W) :=
  ∀ q t, Visits e p s q t → holds q t

theorem local_of_safe (all : Safe e holds p s) : localCalls e holds p s := by
  induction p generalizing s with
  | done | blocked => trivial
  | read f ih => exact ih s (fun q t hit => all q t (.read hit))
  | write _ _ ih => exact ih (fun q t hit => all q t (.write hit))
  | request q k ih =>
    exact ⟨all _ _ .here,fun v u ran => ih v (fun q t hit => all q t (.after ran hit))⟩

theorem safe_of_local (closed : Closed e holds) (ok : localCalls e holds p s) :
    Safe e holds p s := by
  intro q t hit
  induction hit with
  | read _ ih | write _ ih => exact ih ok
  | here => exact ok.1
  | inside _ ih => exact ih (closed _ _ ok.1)
  | after ran _ ih => exact ih (ok.2 _ _ ran)

theorem local_iff (closed : Closed e holds) : localCalls e holds p s ↔ Safe e holds p s :=
  ⟨safe_of_local closed,local_of_safe⟩

theorem reachable (e : Expansion W Q R) (p : Plan W Q R A) (s : W) :
    Closed e (Visits e p s) ∧ localCalls e (Visits e p s) p s :=
  ⟨fun _ _ outer => local_of_safe (fun _ _ inner => outer.descend inner),
    local_of_safe (fun _ _ hit => hit)⟩

theorem safe_iff :
    Safe e holds p s ↔ ∃ inv, Closed e inv ∧ localCalls e inv p s ∧
      ∀ q t, inv q t → holds q t := by
  refine ⟨fun all => ⟨_,(reachable e p s).1,(reachable e p s).2,all⟩,?_⟩
  rintro ⟨inv,closed,ok,imp⟩ q t hit
  exact imp q t (safe_of_local closed ok q t hit)

theorem bind_iff {k : A → Plan W Q R B} :
    Safe e holds (p.bind k) s ↔ Safe e holds p s ∧
      ∀ a t, Runs (plain e) p s a t → Safe e holds (k a) t := by
  constructor
  · intro all
    exact ⟨fun q u hit => all _ _ (Visits.bind_left hit),
      fun _ _ ran _ _ hit => all _ _ (Visits.bind_right ran hit)⟩
  · rintro ⟨left,right⟩ q u hit
    rcases Visits.bind_iff.mp hit with site | ⟨a,t,ran,site⟩
    · exact left q u site
    · exact right a t ran q u site

end RequestInvariant
end JsProof.Flow

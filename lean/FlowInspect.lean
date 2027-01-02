import FlowCounterexample
import FlowVisitSequence

/-!
Executes the verification conditions for decidable request policies.
The Boolean guard needs an agreement proof before a result is usable.
Running out of depth preserves the next request and its world. It
cannot decide whether a larger budget will succeed or fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

variable {W Q R A B : Type}

inductive Observation (W Q A : Type) where
  | returned (answer : A) (state : W)
  | failed (fault : Fault W Q)
  | pending (request : Q) (state : W)

def Observation.next (answer : Observation W Q A)
    (f : A → W → Observation W Q B) : Observation W Q B :=
  match answer with
  | .returned a t => f a t
  | .failed fault => .failed fault
  | .pending q s => .pending q s

def walk (handle : Q → W → Observation W Q R) :
    Plan W Q R A → W → Observation W Q A
  | .done a, s => .returned a s
  | .blocked why, s => .failed (.unsupported why s)
  | .read f, s => walk handle (f s) s
  | .write u p, _ => walk handle p u
  | .request q k, s => (handle q s).next (fun r t => walk handle (k r) t)

def search (e : Expansion W Q R) (allow : Q → W → Bool) :
    Nat → Q → W → Observation W Q R
  | 0 => .pending
  | n+1 => fun q s => if allow q s then walk (search e allow n) (e q) s
                     else .failed (.denied q s)

def inspect (e : Expansion W Q R) (allow : Q → W → Bool) (depth : Nat)
    (p : Plan W Q R A) (s : W) : Observation W Q A :=
  walk (search e allow depth) p s

def Agrees (m : System W Q R) (allow : Q → W → Bool) : Prop :=
  ∀ q s, allow q s = true ↔ m.permit q s

/-- A pending observation identifies a real request. The negative
claim applies only at its own budget. A fault refutes every budget. -/
def Evidence (m : System W Q R) (n : Nat) (p : Plan W Q R A) (s : W) :
    Observation W Q A → Prop
  | .returned a t => ∃ d, Depth m p s a t d ∧ d ≤ n
  | .failed fault => Fails m p s fault
  | .pending q t => Visits m.expand p s q t ∧ ∀ post, ¬ check m n p post s

variable {m : System W Q R} {p : Plan W Q R A} {k : A → Plan W Q R B}
  {a : A} {s t u : W} {q : Q} {n : Nat} {allow : Q → W → Bool}
  {obs : Observation W Q A} {fault : Fault W Q} {post : Post W A}

theorem Evidence.bind {f : A → W → Observation W Q B}
    (left : Evidence m n p s obs) (right : ∀ v w, Evidence m n (k v) w (f v w)) :
    Evidence m n (p.bind k) s (obs.next f) := by
  cases obs with
  | failed _ => exact Fails.before left
  | pending _ _ =>
    exact ⟨Visits.bind_left left.1,fun goal h => left.2 _ (check_bind.mp h)⟩
  | returned a t =>
    obtain ⟨i,cost,le⟩ := left
    specialize right a t
    rw [Observation.next]
    cases h : f a t with
    | failed _ =>
      rw [h] at right
      exact Fails.follow cost.runs right
    | pending _ _ =>
      rw [h] at right
      refine ⟨Visits.bind_iff.mpr (.inr ⟨_,_,cost.runs.erase,right.1⟩),?_⟩
      intro goal sat
      exact right.2 goal ((cost n _).mp (check_bind.mp sat)).2
    | returned _ _ =>
      rw [h] at right
      obtain ⟨j,tail,room⟩ := right
      exact ⟨_,cost.bind tail,Nat.max_le.mpr ⟨le,room⟩⟩

theorem Evidence.read {f : W → Plan W Q R A} (body : Evidence m n (f s) s obs) :
    Evidence m n (.read f) s obs := by
  cases obs with
  | returned => obtain ⟨_,cost,le⟩ := body; exact ⟨_,cost.read,le⟩
  | failed => exact Fails.read body
  | pending => exact ⟨.read body.1,body.2⟩

theorem Evidence.write (body : Evidence m n p t obs) :
    Evidence m n (.write t p) s obs := by
  cases obs with
  | returned => obtain ⟨_,cost,le⟩ := body; exact ⟨_,cost.write,le⟩
  | failed => exact Fails.write body
  | pending => exact ⟨.write body.1,body.2⟩

theorem Evidence.send {reply : Observation W Q R}
    (ok : m.permit q s) (body : Evidence m n (m.expand q) s reply) :
    Evidence m (n+1) (.send q) s reply := by
  cases reply with
  | returned => obtain ⟨_,cost,le⟩ := body; exact ⟨_,cost.send ok,Nat.succ_le_succ le⟩
  | failed => exact Fails.inside ok body
  | pending => exact ⟨.inside body.1,fun goal h => body.2 goal h.2⟩

theorem walk_evidence {handle : Q → W → Observation W Q R}
    (valid : ∀ q s, Evidence m n (.send q) s (handle q s)) :
    Evidence m n p s (walk handle p s) := by
  induction p generalizing s with
  | done => exact ⟨_,Depth.done,Nat.zero_le _⟩
  | blocked => exact Fails.unsupported
  | read _ ih => exact Evidence.read (ih s)
  | write _ _ ih => exact Evidence.write ih
  | request q k ih => exact Evidence.bind (k := k) (valid q s) (fun v w => ih v (s := w))

theorem inspected (same : Agrees m allow) :
    Evidence m n p s (inspect m.expand allow n p s) := by
  apply walk_evidence
  induction n with
  | zero => exact fun _ _ => ⟨.here,fun _ impossible => False.elim impossible⟩
  | succ n ih =>
    intro q s
    simp only [search]
    split
    next ok => exact Evidence.send ((same q s).mp ok) (walk_evidence ih)
    next no => exact Fails.denied (fun ok => no ((same q s).mpr ok))

theorem inspected_as (same : Agrees m allow) (result : inspect m.expand allow n p s = obs) :
    Evidence m n p s obs := result ▸ inspected same

theorem returned_iff (same : Agrees m allow) :
    inspect m.expand allow n p s = .returned a t ↔ ∃ d, Depth m p s a t d ∧ d ≤ n := by
  refine ⟨fun h => inspected_as same h,?_⟩
  rintro ⟨d,cost,le⟩
  cases result : inspect m.expand allow n p s with
  | failed f =>
    have no : Fails m p s f := inspected_as same result
    exact absurd cost.runs no.no_run
  | pending q u =>
    have none := inspected_as same result
    exact absurd ((cost n (fun _ _ => True)).mpr ⟨le,trivial⟩) (none.2 _)
  | returned a' t' =>
    obtain ⟨_,other,_⟩ := inspected_as same result
    obtain ⟨_,rfl,rfl⟩ := cost.unique other
    rfl

theorem check_iff (same : Agrees m allow) :
    check m n p post s ↔ ∃ a t, inspect m.expand allow n p s = .returned a t ∧ post a t := by
  constructor
  · intro proof
    obtain ⟨a,t,ran,ok⟩ := sound proof
    obtain ⟨d,cost⟩ := Depth.realized ran
    exact ⟨a,t,(returned_iff same).mpr ⟨d,cost,((cost n post).mp proof).1⟩,ok⟩
  · rintro ⟨_,_,result,ok⟩
    obtain ⟨_,cost,le⟩ := (returned_iff same).mp result
    exact (cost n _).mpr ⟨le,ok⟩

theorem good_eventually (same : Agrees m allow) (ran : Runs m p s a t) :
    ∃ d, ∀ n ≥ d, inspect m.expand allow n p s = .returned a t := by
  obtain ⟨d,cost⟩ := Depth.realized ran
  exact ⟨d,fun _ le => (returned_iff same).mpr ⟨d,cost,le⟩⟩

theorem failed_eventually (same : Agrees m allow) (bad : Fails m p s fault) :
    ∃ d, ∀ n ≥ d, inspect m.expand allow n p s = .failed fault := by
  induction bad with
  | unsupported => exact ⟨0,fun _ _ => rfl⟩
  | read _ ih | write _ ih => exact ih
  | denied no =>
    refine ⟨1,?_⟩
    intro n enough
    cases n with
    | zero => exact absurd enough (Nat.not_succ_le_zero _)
    | succ n =>
      have denied := fun ok => no ((same _ _).mp ok)
      simp only [inspect,walk,search,ite_eq_right denied,Observation.next]
  | inside ok _ ih =>
    obtain ⟨d,left⟩ := ih
    refine ⟨d+1,?_⟩
    intro n enough
    cases n with
    | zero => exact absurd enough (Nat.not_succ_le_zero _)
    | succ n =>
      have hit := left n (Nat.le_of_succ_le_succ enough)
      unfold inspect at hit
      simp only [inspect,walk,search,ite_eq_left ((same _ _).mpr ok),hit,Observation.next]
  | after ok ran _ ih =>
    obtain ⟨d,left⟩ := good_eventually same ran
    obtain ⟨i,right⟩ := ih
    refine ⟨max (d+1) i,?_⟩
    intro n enough
    obtain ⟨l,r⟩ := Nat.max_le.mp enough
    cases n with
    | zero => exact absurd l (Nat.not_succ_le_zero _)
    | succ n =>
      have hit := left n (Nat.le_of_succ_le_succ l)
      unfold inspect at hit
      simp only [inspect,walk,search,ite_eq_left ((same _ _).mpr ok),hit,Observation.next]
      exact right _ r

theorem failed_iff (same : Agrees m allow) :
    (∃ n, inspect m.expand allow n p s = .failed fault) ↔ Fails m p s fault := by
  refine ⟨fun ⟨_,h⟩ => inspected_as same h,?_⟩
  intro bad
  obtain ⟨n,hit⟩ := failed_eventually same bad
  exact ⟨n,hit _ (Nat.le_refl _)⟩

end JsProof.Flow.Conditions

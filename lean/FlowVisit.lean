import FlowLaws

/-!
Requests that a program actually reaches, defined independently of any
contract. The second part of a request is reachable only after an actual
execution of the first part, with the result and state that it produced.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

variable {W Q R A : Type}

def plain (e : Expansion W Q R) : System W Q R := ⟨e,fun _ _ => True⟩

inductive Visits (e : Expansion W Q R) :
    {A : Type} → Plan W Q R A → W → Q → W → Prop where
  | read : Visits e (f s) s target atState → Visits e (.read f) s target atState
  | write : Visits e p t target atState → Visits e (.write t p) s target atState
  | here : Visits e (.request q f) s q s
  | inside : Visits e (e q) s target atState → Visits e (.request q f) s target atState
  | after : Runs (plain e) (e q) s a t → Visits e (f a) t target atState →
      Visits e (.request q f) s target atState

variable {sys : System W Q R} {x : Plan W Q R A} {s t : W} {a : A}

theorem Runs.authorized (h : Runs sys x s a t) :
    ∀ q u, Visits sys.expand x s q u → sys.permit q u := by
  induction h with
  | done => exact fun _ _ v => by cases v
  | read _ ih =>
    intro q u v
    cases v with
    | read step => exact ih q u step
  | write _ ih =>
    intro q u v
    cases v with
    | write step => exact ih q u step
  | request permission head _ body next =>
    intro q u v
    cases v with
    | here => exact permission
    | inside step => exact body q u step
    | after ran step =>
      obtain ⟨rfl,rfl⟩ := head.erase.deterministic ran
      exact next q u step

/-- Completeness of the policy instrumentation. This quantifies over
operational call sites, including those not visible in a static call graph. -/
theorem Runs.enforce (h : Runs (plain e) x s a t) (permit : Q → W → Prop)
    (allowed : ∀ q u, Visits e x s q u → permit q u) :
    Runs ⟨e,permit⟩ x s a t := by
  induction h with
  | done => exact .done
  | read _ ih => exact .read (ih fun q u v => allowed q u (.read v))
  | write _ ih => exact .write (ih fun q u v => allowed q u (.write v))
  | request _ head _ body next =>
    exact .request (allowed _ _ .here)
      (body fun q u v => allowed q u (.inside v))
      (next fun q u v => allowed q u (.after head v))

theorem Runs.policy_iff :
    Runs sys x s a t ↔
      Runs sys.erase x s a t ∧ ∀ q u, Visits sys.expand x s q u → sys.permit q u := by
  exact ⟨fun h => ⟨h.erase,h.authorized⟩, fun ⟨h,ok⟩ =>
    Runs.enforce (e := sys.expand) h sys.permit ok⟩

theorem wp.policy_iff {post : Post W A} :
    wp sys x post s ↔ wp sys.erase x post s ∧
      ∀ q u, Visits sys.expand x s q u → sys.permit q u := by
  constructor
  · rintro ⟨a,t,run,ok⟩
    exact ⟨⟨a,t,run.erase,ok⟩,run.authorized⟩
  · rintro ⟨⟨a,t,run,ok⟩,allowed⟩
    exact ⟨a,t,Runs.policy_iff.mpr ⟨run,allowed⟩,ok⟩

end JsProof.Flow

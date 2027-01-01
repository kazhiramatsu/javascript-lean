import FlowContract

/-!
An executable sub-policy for kernel reduction under symbolic parameters.
Every dynamic request checks the chosen Boolean predicate in its current
world. Its soundness proof discharges the corresponding contract obligation,
including requests made inside callbacks or constructors.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Screen
abbrev Policy := Request → World → Bool

def expandWith (m : Module) (accept : Policy) (q : Request) : Action Val :=
  .read fun s => if accept q s then expand m q else .blocked "undischarged call"

def compute (m : Module) (accept : Policy) {A : Type} (n : Nat) (p : Action A) (s : World) :=
  run (expandWith m accept) n p s

def Admissible (m : Module) (cs : Contracts) (accept : Policy) : Prop :=
  ∀ q s, accept q s = true → permit m cs q s

variable {A : Type} {m : Module} {cs : Contracts} {accept : Policy}
  {p : Plan World Request Reply A} {s t : World} {a : A}

theorem exact_iff :
    Runs (plain (expandWith m accept)) p s a t ↔
      Runs (system m (fun q w => accept q w = true)) p s a t := by
  constructor
  · intro ran
    induction ran with
    | done => exact .done
    | read _ ih => exact .read ih
    | write _ ih => exact .write ih
    | @request q w _ _ _ _ _ _ _ _ _ body rest =>
      change Runs _ (expandWith m accept q) w _ _ at body
      rw [expandWith,Runs.read_iff] at body
      cases ok : accept q w with
      | false => rw [ok] at body; cases body
      | true => rw [ok] at body; exact .request ok body rest
  · intro ran
    induction ran with
    | done => exact .done
    | read _ ih => exact .read ih
    | write _ ih => exact .write ih
    | @request q w _ _ _ _ _ _ ok _ _ body rest =>
      change accept q w = true at ok
      refine .request trivial ?_ rest
      change Runs _ (expandWith m accept q) w _ _
      rw [expandWith,Runs.read_iff,ok]
      exact body

theorem sound_run (covers : Admissible m cs accept)
    (ran : Runs (plain (expandWith m accept)) p s a t) :
    Runs (guarded m cs) p s a t := by
  have step := exact_iff.mp ran
  clear ran
  induction step with
  | done => exact .done
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | request ok _ _ body rest => exact .request (covers _ _ ok) body rest

theorem sound {B : Type} {p : Action B} {out : Exit B} {n : Nat}
    (covers : Admissible m cs accept) (hit : compute m accept n p s = .done out t) :
    Runs (guarded m cs) p s out t :=
  sound_run covers (run_sound (m := plain (expandWith m accept)) hit)

/-- Local code can dispatch to closures and intrinsics. A call to any
declared module function requires a separate precondition proof. -/
def localOnly (m : Module) : Policy
  | .invoke i .., _ | .enterNew i .., _ => (Module.functionAt m i).isNone
  | .iterate .., _ | .fields .., _ | .derived .., _ | .intercept .., _
  | .instanceCheck .., _ | .instanceStep .., _ => true

theorem local_allowed (m : Module) (cs : Contracts) : Admissible m cs (localOnly m) := by
  intro q s ok
  cases q with
  | invoke i _ _ | enterNew i _ _ _ =>
    rw [localOnly] at ok
    cases found : Module.functionAt m i with
    | some => rw [found] at ok; cases ok
    | none => rw [permit,found]; trivial
  | _ => trivial

theorem local_run {B : Type} {p : Action B} {out : Exit B} {n : Nat}
    (hit : compute m (localOnly m) n p s = .done out t) :
    Runs (guarded m cs) p s out t :=
  sound (local_allowed m cs) hit

/-- The accepted branch exposes both output and final state. Incomplete
observations cannot certify even an unconstrained postcondition. -/
def check {B : Type} (m : Module) (accept : Policy) (n : Nat) (p : Action B)
    (post : Post World (Exit B)) (s : World) : Prop :=
  match compute m accept n p s with
  | .done out t => post out t
  | .blocked _ | .exhausted => False

theorem postcondition {B : Type} {p : Action B} {post : Post World (Exit B)} {n : Nat}
    (covers : Admissible m cs accept) (hit : check m accept n p post s) :
    wp (guarded m cs) p post s := by
  rw [check] at hit
  cases ran : compute m accept n p s with
  | done out t => rw [ran] at hit; exact ⟨_,_,sound covers ran,hit⟩
  | blocked | exhausted => rw [ran] at hit; exact False.elim hit

/-- A projection can retain arbitrary data, including an object graph,
exception payload or the whole world. No decidable equality is needed. -/
def observe {B C : Type} (m : Module) (accept : Policy) (n : Nat) (p : Action B)
    (read : Exit B → World → C) (s : World) : Option C :=
  match compute m accept n p s with
  | .done out t => some (read out t)
  | .blocked _ | .exhausted => none

theorem observed {B C : Type} {p : Action B} {read : Exit B → World → C} {n : Nat}
    {result : C} {post : Post World (Exit B)}
    (covers : Admissible m cs accept) (hit : observe m accept n p read s = some result)
    (ok : ∀ out t, read out t = result → post out t) :
    wp (guarded m cs) p post s := by
  refine postcondition (n := n) covers ?_
  rw [observe] at hit
  rw [check]
  cases ran : compute m accept n p s with
  | done out t => rw [ran] at hit; exact ok out t (Option.some.inj hit)
  | blocked | exhausted => rw [ran] at hit; cases hit

end JsProof.Flow.Screen

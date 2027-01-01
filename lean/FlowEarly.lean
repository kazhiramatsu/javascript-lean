import FlowVisit
import FlowMachine

/-!
An early error stops a source before any evaluation. Both the isolated
violation and a successful check are required. Unsupported input cannot
by itself prove a syntax error. The VM step is terminal for every choice
of evaluation plan, machine, request policy and incoming state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Early

variable {W Q R A : Type} {sys : System W Q R} {s t : W}

/-- Check a local syntax violation before attempting any evaluation.
An unsupported grammar without a certificate is handled separately. -/
def screen (rejects : Bool) (p : Plan W Q R A) : Plan W Q R (Option A) :=
  if rejects then .done none else p.bind fun a => .done (some a)

def Rejected (violation : Prop) (check : Bool) : Prop :=
  violation ∧ ∀ (W Q R A : Type) (sys : System W Q R) (s : W) (p : Plan W Q R A),
    Runs sys (screen check p) s none s ∧
    (∀ a t, Runs sys (screen check p) s a t → a = none ∧ t = s) ∧
    ∀ q t, ¬ Visits sys.expand (screen check p) s q t

theorem rejected {violation : Prop} {check : Bool}
    (found : check = true) (witness : violation) : Rejected violation check := by
  subst check
  refine ⟨witness,?_⟩
  intro W Q R A machine initial p
  have no : Runs machine (screen true p) initial none initial := .done
  refine ⟨no,fun _ _ run => run.deterministic no,?_⟩
  intro q t seen
  change Visits _ (.done _) _ _ _ at seen
  cases seen

theorem proceed {p : Plan W Q R A} {a : A} :
    Runs sys (screen false p) s (some a) t ↔ Runs sys p s a t := by
  change Runs sys (p.bind _) _ _ _ ↔ _
  constructor
  · intro h
    obtain ⟨v,w,run,done⟩ := Runs.bind_iff.mp h
    have same : Runs sys (.done (some v)) w (some a) t := done
    cases same
    exact run
  · intro h
    exact h.bind .done

/-- The strict profile may use a proved violation in the unmodified
Script if the grammar supplies a proof that this violation survives
insertion of the strict directive. In either case the error witness below
is a witness for the requested mode. -/
def scriptCheck (check : Bool → String → Bool) (strict : Bool) (src : String) :=
  check strict src || (strict && check false src)

theorem detected {check : Bool → String → Bool} {strict src} (h : check strict src = true) :
    scriptCheck check strict src = true := by
  rw [scriptCheck,h]
  rfl

theorem inherited {check : Bool → String → Bool} {src} (h : check false src = true) :
    scriptCheck check true src = true := by
  rw [scriptCheck,h]
  cases check true src <;> rfl

structure NoEntry (violation : Prop) (check : Bool) : Prop where
  certificate : Rejected violation check
  halt : ∀ (W Q R A : Type) (expand : Expansion W Q R) (s : W) (p : Plan W Q R A),
    VM.step expand (VM.start (screen check p) s) = .stopped none s

variable {violation : Prop} {check : Bool}

theorem noEntry (h : check = true) (bad : violation) : NoEntry violation check := by
  subst check
  exact ⟨rejected rfl bad,fun _ _ _ _ _ _ _ => rfl⟩

/-- No sequence of internal steps can reach a second instruction.
This covers diverging continuations too. -/
theorem NoEntry.no_step (h : NoEntry violation check) {e : Expansion W Q R}
    {p : Plan W Q R A} {c : VM.Config W Q R (Option A)}
    (steps : VM.Trace e (VM.start (screen check p) s) c) :
    c = VM.start (screen check p) s := by
  cases steps with
  | refl => rfl
  | next edge _ =>
    rw [h.halt] at edge
    cases edge

theorem NoEntry.no_request (h : NoEntry violation check) {p : Plan W Q R A}
    {q : Q} {e : Expansion W Q R} : ¬ Visits e (screen check p) s q t :=
  (h.certificate.2 _ _ _ _ (plain e) s p).2.2 q t

/-- The syntactic exclusion can also rule out an independently written
parser. Its obligation is to enforce the same static rule on every
successful parse, for every source. The parser may use effects. -/
theorem NoEntry.reject_parser (h : NoEntry violation check) {S P : Type}
    {parse : S → Plan W Q R P} {src : S} {forbidden : S → Prop}
    (witness : violation → forbidden src)
    (sound : ∀ x w a u, Runs sys (parse x) w a u → ¬ forbidden x)
    {continueWith : P → Plan W Q R A} {out : A} :
    ¬ Runs sys ((parse src).bind continueWith) s out t := by
  intro success
  obtain ⟨p,u,start,_⟩ := Runs.bind_iff.mp success
  exact sound src s p u start (witness h.certificate.1)

end JsProof.Flow.Early

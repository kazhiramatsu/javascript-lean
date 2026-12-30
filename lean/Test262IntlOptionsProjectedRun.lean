import ObjectIntlOptionsProjectedReceiver
import Test262IntlOptionsProjectedRead
import Test262ClassProbe

/-!
A present field must have the asserted text and an absent field must yield
undefined. For verifyProperty prove the helper's mutation, readback,
restoration and deletion on any ordinary carrier of the fresh descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionsProjected
open Values Objects


open Intl.OptionsProjected
open Intl.Options (ascii Decision)
open Intl.Options.Choice (Input textValue)
open Classes.WithProperties (Probe trip trip_probe trial trial_different)

def decideClaim (helpers : Bool) (s : Site) : Decision → Claim → Bool
  | .rangeError,.range => !helpers
  | .accepted t,.field present expected => !helpers &&
      decide (value s t = expected.map textValue) &&
      decide (present = none ∨ present = some (value s t).isSome)
  | .accepted t,.probe expected => helpers &&
      decide (value s t = some (textValue expected)) && (trial (textValue expected)).isSome
  | _,_ => false

def ProbeOK (k : String) (v : Objects.Value) :=
  ∃ test, trial v = some test ∧ v ≠ test ∧
    ∀ (h : Classes.Store) i o, h.node i = some o → o.own (Intl.Options.field k) = some (.fresh v) →
    ∀ call, Probe call h i (Intl.Options.field k) v test true (trip h i o (Intl.Options.field k) v test true)

theorem probe_ok {k v} (ok : (trial v).isSome = true) : ProbeOK k v := by
  cases choice : trial v with
  | none => rw [choice] at ok;cases ok
  | some test =>
    refine ⟨test,choice,trial_different choice,?_⟩
    exact fun h i o node own call => trip_probe call node own _

inductive TrueClaim (s : Site) : Bool → Decision → Claim → Prop where
  | failure : RangeFailure → TrueClaim s false .rangeError .range
  | ordinary : Returns s.field (expected.map textValue) →
      (present = none ∨ present = some (expected.map textValue).isSome) →
      value s t = expected.map textValue →
      TrueClaim s false (.accepted t) (.field present expected)
  | descriptor : Returns s.field (some (textValue expected)) → ProbeOK s.field.key (textValue expected) →
      value s t = some (textValue expected) → TrueClaim s true (.accepted t) (.probe expected)

theorem trueClaim {flag s x d c} (run : Evaluated s x d) (ok : decideClaim flag s d c = true) :
    TrueClaim s flag d c := by
  cases d with
  | rangeError =>
    cases c with
    | range =>
      cases flag with
      | true => cases ok
      | false => exact .failure (run.abrupt rfl).2
    | _ => cases ok
  | accepted t =>
    have created := run.success t rfl
    cases c with
    | field pres expected =>
      rw [decideClaim,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq,Bool.not_eq_true'] at ok
      obtain ⟨⟨f,e⟩,member⟩ := ok
      rw [e] at created member
      rw [f]
      exact .ordinary created member e
    | probe expected =>
      rw [decideClaim,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨f,e⟩,can⟩ := ok
      rw [e] at created
      rw [f]
      exact .descriptor created (probe_ok can) e
    | range => cases ok

def check (helpers : Bool) (q : Query) := closed q.site q.supplied && usable q.supplied &&
  decideClaim helpers q.site (decision q.site.field q.supplied) q.claim

def Checked (helpers : Bool) (q : Query) :=
  ∃ d, Evaluated q.site q.supplied d ∧ TrueClaim q.site helpers d q.claim

theorem checked {flag q} (ok : check flag q = true) : Checked flag q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  have run := evaluated ok.1.1 ok.1.2
  exact ⟨_,run,trueClaim run ok.2⟩

inductive Completed (helpers : Bool) : List Query → Prop where
  | done : Completed helpers []
  | step : Checked helpers q → Completed helpers rest → Completed helpers (q::rest)

theorem completed {flag xs} (ok : xs.all (check flag) = true) : Completed flag xs := by
  induction xs with
  | nil => exact .done
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (checked ok.1) (ih ok.2)

def verify (helpers : Bool) (p : Program) := decide (p.helper = helpers ∧ p.calls ≠ []) &&
  p.calls.all (check helpers)

def Passed (helpers : Bool) (p : Program) :=
  (p.helper = helpers ∧ p.calls ≠ []) ∧ Completed helpers p.calls

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,completed ok.2⟩

end JsProof.Test262.IntlOptionsProjected

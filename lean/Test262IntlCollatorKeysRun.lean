import ObjectIntlCollatorKeysUsage

/-!
Service assertions and their data conditions. All mandatory
readbacks are proved for arbitrary matching catalogs. Missing optional
properties take the continue branch. Private-use and attribute examples
do not assume any specific locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorKeys
open Values Objects


open Intl.CollatorKeys
open Intl.Options (ascii)
open Intl.Preference (Features)
open Values (Text)

inductive Profile where
  | optional | co | tags | usage
  deriving Repr, Lean.ToExpr, DecidableEq

structure Test where
  trial : Trial
  expected : Answer
  deriving Repr, Lean.ToExpr

inductive Program where
  | table (axis : Axis) (tests : List Test)
  | plain (r : Request) (expected : Text)
  | pair (a b : Request)
  | probes (rows : List Probe)
  deriving Repr, Lean.ToExpr

def accepts (axis : Axis) (t : Test) :=
  decide (axis = t.trial.axis) && t.trial.ready && feasible t.trial &&
    decide (t.trial.result = t.expected)

def Accepted (axis : Axis) (t : Test) :=
  axis = t.trial.axis ∧ Agrees sample t.trial ∧
  (∀ h, Read h t.trial.options (Intl.Options.field axis.name) t.trial.option.value) ∧
  ∀ (d : Data) (f : Features), Agrees d t.trial →
    (∀ h, Readback h f axis (t.trial.apply d)) ∧
    (axis.visible f = true → inspected t.trial d f = some t.expected) ∧
    (axis.visible f = false → inspected t.trial d f = none ∧
      (surface f axis (t.trial.apply d)).own (Intl.Options.field axis.name) = none)

theorem accepted {a t} (ok : accepts a t = true) : Accepted a t := by
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at ok
  have h := ok.1.1.1
  subst a
  refine ⟨rfl,exampleData ok.1.2,fun h => option_read h _,?_⟩
  intro d f data
  refine ⟨fun h => readback h _ _ _,?_,fun no => skips no d⟩
  intro yes
  rw [inspected,yes,agrees ok.1.1.2 data,ok.2];rfl

def single (r : Request) (d : Data) :=
  d.result .sort r.base .co r.ext none

def relevant : Axis → Profile
  | .co => .co
  | .kn | .kf => .optional

def category : Program → Profile
  | .table k _ => relevant k
  | .plain .. | .pair .. => .tags
  | .probes .. => .usage

def complete : Program → Bool
  | .table k rows => !rows.isEmpty && rows.all (accepts k)
  | .plain r expected => r.ext.isNone && decide (expected = ascii "default")
  | .pair a b => decide (a = b)
  | .probes rows => !rows.isEmpty && rows.all Probe.accepts

def verify (profile : Profile) (p : Program) := decide (profile = category p) && complete p

def Matches : Program → Prop
  | .table k rows => rows.isEmpty = false ∧ ∀ t ∈ rows, Accepted k t
  | .plain r expected => ∀ (d : Data) (f : Features),
    (single r d).value = .string expected ∧ ∀ h, Readback h f .co (single r d)
  | .pair a b => ∀ (d : Data) (f : Features),
    single a d = single b d ∧
    ∀ h, Readback h f .co (single a d) ∧ Readback h f .co (single b d)
  | .probes rows => rows.isEmpty = false ∧ ∀ p ∈ rows, ∀ d, p.available d → Verified p d

def Passed (profile : Profile) (p : Program) := profile = category p ∧ Matches p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have check := ok.2
  cases p with
  | table k rows =>
    rw [complete,Bool.and_eq_true,Bool.not_eq_true',checked_all] at check
    exact ⟨check.1,fun _ m => accepted (check.2 _ m)⟩
  | plain r tag =>
    rw [complete,Bool.and_eq_true,decide_eq_true_eq] at check
    intro d f
    refine ⟨?_,fun _ => readback _ _ _ _⟩
    have no : r.ext = none := by
      cases e : r.ext with
      | none => rfl
      | some _ => rw [e] at check; cases check.1
    rw [single,no,plain,check.2]
  | pair a b =>
    rw [complete,decide_eq_true_eq] at check
    exact fun d _ => ⟨congrArg (fun r => single r d) check,fun _ =>
      ⟨readback _ _ _ _,readback _ _ _ _⟩⟩
  | probes rows =>
    rw [complete,Bool.and_eq_true,Bool.not_eq_true',checked_all] at check
    exact ⟨check.1,fun _ m _ extra => Intl.CollatorKeys.verified (check.2 _ m) extra⟩

end JsProof.Test262.IntlCollatorKeys

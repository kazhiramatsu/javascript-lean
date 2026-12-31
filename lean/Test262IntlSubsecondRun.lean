import Test262IntlSubsecondRead

/-!
The assertions are checked against the computed partition, not
against a hardwired answer table. Verify both inputs at each precision,
including the two initializers which return a RangeError on the parts
path. Locale conditions are English mm:ss, Latin digits, a full stop
fractional separator and the UTC civil date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecond
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Subsecond
open PromiseMethod (take Reader)
open Intl.Options (ascii)


def result (x : Stamp) (parts : Bool) (s : Setting) :=
  if parts then Expect.fields (pad 2 x.minute) (pad 2 x.second) (fraction x s)
  else .text (stringify x s)

def expected (x y : Stamp) (parts : Bool) (ss : List Setting) : Pairs :=
  ss.map fun s => (result x parts s,result y parts s)

def verify (p : Program) := p.left.valid && p.right.valid &&
  decide (p.expected = expected p.left p.right p.parts (settings p.parts))

inductive Checked (x : Stamp) (s : Setting) : Bool → Expect → Prop where
  | text : stringify x s = value → Checked x s false (.text value)
  | fields {mins secs : Text} {f : Option Text} : Materialized (splitAt x s) → splitAt x s = pieces mins secs f →
      (splitAt x s).length = (if f.isSome then 5 else 3) →
      Checked x s true (.fields mins secs f)

theorem checked (x : Stamp) (parts : Bool) (s : Setting) : Checked x s parts (result x parts s) := by
  cases parts with
  | false => exact .text rfl
  | true => exact .fields (built x s) rfl (by cases s <;> rfl)

inductive Checks (x y : Stamp) (parts : Bool) : List Setting → Pairs → Prop where
  | done : Checks x y parts [] []
  | pair : Initialized s → Checked x s parts a → Checked y s parts b →
      Checks x y parts ss ps → Checks x y parts (s::ss) ((a,b)::ps)

theorem checks (x y parts ss) : Checks x y parts ss (expected x y parts ss) := by
  induction ss with
  | nil => exact .done
  | cons s ss ih => exact .pair (initialized s) (checked ..) (checked ..) ih

structure Passed (p : Program) : Prop where
  left : Ready p.left
  right : Ready p.right
  receiver : ∀ proto fn h, Intl.DateAccess.Received proto fn h
  rejected : p.parts = true → Rejected 0 ∧ Rejected 4
  source : Checks p.left p.right p.parts (settings p.parts) p.expected
  truncates : ∀ x n, scaled x n * divisor n ≤ x.milli ∧ x.milli < (scaled x n+1) * divisor n

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ready ok.1.1,ready ok.1.2,Intl.DateAccess.received,fun _ => invalid,
    ok.2.symm ▸ checks _ _ _ _,truncated⟩

end JsProof.Test262.IntlSubsecond

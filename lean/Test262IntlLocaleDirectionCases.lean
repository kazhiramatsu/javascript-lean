import Test262IntlLocaleDirectionRules

/-!
Trial schedules follow the source loops. A native prefix ending in a false comparison carries the precise number of preceding true assertions. This observation is separate from the reference theorem over all matching data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleDirection
open Values Objects


open Intl.LocaleDirection (Tag Data Prepared prepared)
open Intl.LocaleDirection (direction maximize)

inductive Program where
  | long | metadata | unlisted | missing | present | privateUse | max
  deriving Repr, DecidableEq, Lean.ToExpr

def base := "abcdefgh"
def special := ["Zyyy","Zinh","Zzzz","Brai"]
def privateScripts := ["Aaaa","Qaaq","True"]
def known := [("Latn",false),("Arab",true)]
def bare : List Tag := (languages.map fun s => literal s) ++ [literal "pa",⟨"pa",none,some "PK"⟩]

def grid (s : String) (b : Option Bool) : List Trial :=
  languages.map fun l => ⟨literal l (some s),.fixed b⟩

def Program.rows : Program → List Trial
  | .long => [⟨literal base,.fixed none⟩,
    ⟨literal base (some "Latn"),.fixed (some false)⟩,
    ⟨literal base (some "Arab"),.fixed (some true)⟩,
    ⟨literal base (some "Zzzz"),.fixed none⟩]
  | .metadata => special.flatMap fun k => grid k none
  | .unlisted => [⟨literal "ar" (some "Zxxx"),.notLeft⟩,⟨literal "ur" (some "Aran"),.notLeft⟩]
  | .missing => bare.map fun t => ⟨t,.invariant⟩
  | .present => known.flatMap fun k => grid k.1 (some k.2)
  | .privateUse => privateScripts.flatMap fun k => grid k none
  | .max => [⟨literal base,.noScript⟩]

def Program.stop : Program → Option Nat
  | .missing => some 4
  | .present | .max => none
  | _ => some 0

def Program.control (p : Program) := p.rows.flatMap fun r => r.assertions sample true

def failed : List Bool → Option Nat
  | [] => none
  | false::_ => some 0
  | true::bs => (failed bs).map Nat.succ

inductive Observed : List Bool → Option Nat → Prop where
  | done : Observed [] none
  | stop : Observed (false::xs) (some 0)
  | step : Observed xs out → Observed (true::xs) (out.map Nat.succ)

theorem first (xs : List Bool) : Observed xs (failed xs) := by
  induction xs with
  | nil => exact .done
  | cons b xs ih => cases b; exact .stop; exact .step ih

def Satisfied (r : Trial) :=
  (∀ (S : Type) p (h : Heap S), Prepared r.tag p h) ∧
  assumptions sample r.tag r.question ∧
  ∀ d, assumptions d r.tag r.question →
    (r.assertions d false).all id = true ∧
    (∀ (S : Type) p (h : Heap S), Intl.LocaleDirection.Result d r.tag h p) ∧
    (∀ (S : Type) p (h : Heap S), Intl.LocaleDirection.Result d (maximize d r.tag) h p)

theorem satisfied {r} (ok : Trial.admitted r = true) : Satisfied r := by
  rw [Trial.admitted,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨fun _ _ _ => prepared ok.1.1 _ _,ok.2,fun d facts => ⟨all_true d _ _ ok.1.2 facts,
    fun _ _ _ => Intl.LocaleDirection.observed ..,fun _ _ _ => Intl.LocaleDirection.observed ..⟩⟩

def verify (difference : Bool) (p : Program) :=
  decide (p.stop.isSome = difference) && p.rows.all Trial.admitted &&
    decide (failed p.control = p.stop)

structure Passed (difference : Bool) (p : Program) : Prop where
  distinct : p.stop.isSome = difference
  reference : ∀ r ∈ p.rows, Satisfied r
  comparison : Observed p.control p.stop

theorem verified {b p} (ok : verify b p = true) : Passed b p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,checked_all,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,fun _ hit => satisfied (ok.1.2 _ hit),?_⟩
  rw [← ok.2]
  exact first _

end JsProof.Test262.IntlLocaleDirection

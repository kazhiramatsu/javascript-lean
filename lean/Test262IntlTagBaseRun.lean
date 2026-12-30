import ObjectIntlTagBaseEntries
import Test262IntlTagBaseRead

/-!
Only the reference helper sees the obsolete spellings in the two
negative loops. Their structural impossibility discharges every negative
assertion before either positive pass is attempted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagBase
open Values Objects


open Intl.TagBase (admissible good Good Passes passes Collected collected)
open Intl.Locales (text malformed Invalid invalid)
open ArrayCallback.Dense (buffer request events)

def bad : Objects.Value → Bool
  | .primitive (.text s) => malformed s
  | _ => false

def invalids (xs : List Text) := (xs.map text).all bad

structure Negative (xs : List Text) : Prop where
  excludes : ∀ s ∈ xs, Invalid s
  run : ∀ {S} (call : Calls S) (h : Heap S) proto fn,
    let t := (h.allocate (buffer proto (xs.map text))).2
    ArrayCallback.Executes (ArrayCallback.Dense.ops call fn bad) t (request h.nodes.length fn)
      ⟨.normal .undef,t,events h.nodes.length fn 0 (xs.map text)⟩

theorem excluded {xs : List Text} (ok : invalids xs = true) :
    ∀ s ∈ xs, Invalid s := by
  induction xs with
  | nil => intro _ absent;cases absent
  | cons s xs ih =>
    rw [invalids,List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    intro x mem
    cases mem with
    | head => exact invalid ok.1
    | tail _ m => exact ih ok.2 x m

theorem negative {xs : List Text} (ok : invalids xs = true) (small : xs.length ≤ Arrays.maxLength) :
    Negative xs :=
  ⟨excluded ok,fun call h proto fn => ArrayCallback.Dense.executes call fn (h.node_allocate _)
    (by rw [List.length_map];exact small) ok⟩

def verify : Program → Bool
  | .names xs => decide (xs.length = 1 ∨ xs.length = 19) && admissible xs
  | .entries xs => decide (xs.length = 4 ∨ xs.length = 16) && admissible xs
  | .legacy a b xs => decide (a.length = 17 ∧ b.length = 4 ∧ xs.length = 5) &&
      invalids a && invalids b && admissible xs

def Passed : Program → Prop
  | .names xs => (xs.length = 1 ∨ xs.length = 19) ∧ Good xs ∧ Passes xs
  | .entries xs => (xs.length = 4 ∨ xs.length = 16) ∧ Good xs ∧ Collected xs
  | .legacy a b xs => (a.length = 17 ∧ b.length = 4 ∧ xs.length = 5) ∧
      Negative a ∧ Negative b ∧ Good xs ∧ Passes xs

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | names xs =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,good ok.2,passes (good ok.2)⟩
  | entries xs =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,good ok.2,collected ok.2⟩
  | legacy a b xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨size,irregular⟩,regular⟩,table⟩ := ok
    exact ⟨size,negative irregular (by rw [size.1];decide),
      negative regular (by rw [size.2.1];decide),good table,passes (good table)⟩

end JsProof.Test262.IntlTagBase

import ObjectStringLocaleCase
import Test262Reflexivity

/-! Finite no-argument host observations. This table only contains
inputs. Outputs are derived twice, first by Unicode reference casing
and independently by an arithmetic mapping for the ASCII subset. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Objects.Strings.LocaleCase
open Casing (Direction transform Transformed)
open Values (Text)

def common : List String :=
  ["","true","false","GnulLuNa","-Infinity","NaN","Infinity","Hello, WoRlD!","1","undefined","I","i"]

def lower : List String := ["AB","BJ","/ABC/"]
def upper : List String := ["Ab","bj","/abc/"]

def rows : Direction → List String
  | .lower => common ++ lower
  | .upper => common ++ upper

def ascii (x : String) : Text := (bytes x).map Char.toNat

def admitted : Domain := fun d s =>
  (rows d).any fun x => decide (ascii x = s)

def unit : Direction → Nat → Nat
  | .lower, n => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n
  | .upper, n => if 97 ≤ n ∧ n ≤ 122 then n - 32 else n

def row (d : Direction) (x : String) : Bool :=
  let s := ascii x
  s.all (fun n => decide (n < 128)) && Casing.check d s (s.map (unit d))

theorem checked (d : Direction) : (rows d).all (row d) = true := by
  cases d <;> kernel_rfl

theorem listed {s : Text} {xs : List String}
    (ok : (xs.any fun x => decide (ascii x = s)) = true) :
    ∃ x ∈ xs, ascii x = s := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    cases same : decide (ascii x = s) with
    | true => exact ⟨x,.head _,of_decide_eq_true same⟩
    | false =>
      rw [List.any_cons] at ok
      rw [same] at ok
      obtain ⟨a,b,c⟩ := ih ok
      exact ⟨a,.tail _ b,c⟩

theorem accepted {d : Direction} {x : String} {xs : List String}
    (ok : xs.all (row d) = true) (hit : x ∈ xs) : row d x = true := by
  induction hit with
  | head => exact (Bool.and_eq_true_iff.mp ok).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem finite {d : Direction} {s : Text} (ok : admitted d s = true) :
    s.all (fun n => decide (n < 128)) = true ∧ Casing.Direct d s (s.map (unit d)) := by
  obtain ⟨x,hit,eq⟩ := listed ok
  subst s
  obtain ⟨small,valid⟩ := Bool.and_eq_true_iff.mp (accepted (checked d) hit)
  exact ⟨small,Casing.check_iff.mp valid⟩

structure Observed (engine : Host) : Prop where
  locale : engine.defaultLocale = "en-US"
  cases : ∀ d x, x ∈ rows d → engine.transformCase d (ascii x) = (ascii x).map (unit d)

theorem Observed.agrees (o : Observed engine) : Agrees engine admitted := by
  refine ⟨o.locale,?_⟩
  intro d s ok
  have eq := Casing.transform_iff.mpr (finite ok).2.2.1
  obtain ⟨x,hit,word⟩ := listed ok
  rw [eq,← word]
  exact o.cases d x hit

end JsProof.Objects.Strings.LocaleCase

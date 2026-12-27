import ObjectStringSearchLaws
import Test262StringPosition

/-! The 2025 StringLastIndexOf operation requires
fromIndex + searchLen ≤ len. A longer search string cannot satisfy that
premise, so this fragment accepts only statically justified inputs for
lastIndexOf. A nullish receiver fails before entering that operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000

namespace JsProof.Test262.StringSearch
open Objects.Strings
open StringScripts (Argument Statement)
open Values (Text Number)

def resolve : String → Option Search
  | "endsWith" => some .endsWith
  | "includes" => some .includes
  | "indexOf" => some .indexOf
  | "lastIndexOf" => some .lastIndexOf
  | "startsWith" => some .startsWith
  | _ => none

def library : StringScripts.Library Search where
  resolve := resolve
  name := Search.name
  arity := fun _ => 1
  plan := Search.plan

theorem specified : library.Specified := by
  intro m
  cases m with
  | endsWith => exact StringPosition.listed 20 rfl
  | includes => exact StringPosition.listed 21 rfl
  | indexOf => exact StringPosition.listed 22 rfl
  | lastIndexOf => exact StringPosition.listed 23 rfl
  | startsWith => exact StringPosition.listed 31 rfl

def SafeStart (s q : Text) : Prop :=
  ∀ n : Number, Search.lastStart s q n + q.length ≤ s.length

def text (s : Text) := Argument.simple (.atom (.datum (.text s)))

inductive EndSafe : Argument → List Argument → Prop where
  | undef : EndSafe (.simple (.atom (.datum .undef))) args
  | null : EndSafe (.simple (.atom (.datum .null))) args
  | evidence : SafeStart s q → EndSafe (text s) (text q :: rest)

def compatible : Argument → List Argument → Bool
  | .simple (.atom (.datum .undef)),_ | .simple (.atom (.datum .null)),_ => true
  | .simple (.atom (.datum (.text s))),.simple (.atom (.datum (.text q))) :: _ =>
      decide (q.length ≤ s.length)
  | _,_ => false

theorem compatible_sound (ok : compatible target args = true) : EndSafe target args := by
  unfold compatible at ok
  split at ok
  · exact .undef
  · exact .null
  · exact .evidence (Search.lastStart_valid (of_decide_eq_true ok))
  · cases ok

theorem impossible (longer : s.length < q.length) : ¬SafeStart s q := by
  intro safe
  exact Nat.not_le_of_lt longer (Nat.le_trans (Nat.le_add_left ..) (safe .nan))

def permits : Statement → Bool
  | .invoke method _ target args _ =>
    if method = "lastIndexOf" then compatible target args else true
  | _ => true

def Admitted : Statement → Prop
  | .invoke method _ target args _ => method = "lastIndexOf" → EndSafe target args
  | _ => True

theorem admitted (ok : permits stmt = true) : Admitted stmt := by
  cases stmt with
  | invoke =>
    intro last
    rw [permits,ite_eq_left last] at ok
    exact compatible_sound ok
  | _ => exact True.intro

end JsProof.Test262.StringSearch

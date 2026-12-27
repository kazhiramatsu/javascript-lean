import ObjectStringSubstrReference
import Test262ObjectBoxNumbers
import Test262NumberText

/-! Dense numeric array expressions. Map preserves the source order,
including a distinct negative zero. Each addition uses exact signed
numerators and the project's one-round binary64 operation. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSubstrGrid
open Objects.Strings.Substr.Reference (small bounded limit small_iff)
open Objects.ArraySearch (truncate)
open Values (Number Text)
open Objects.Assign (bind_some_iff)

def half := Number.ofBits 0x3fe0000000000000

theorem half_literal : Decimal.ofParts false 5 (-1) = some half ∧
    NumberOps.Ratio (.number half) 1 2 :=
  ⟨by decide +kernel,by exact ⟨by decide,↑(2^1073 : Nat),by decide +kernel,by decide +kernel⟩⟩

def integers (seeds : List Nat) :=
  let pos := seeds.map Number.ofNat
  pos ++ pos.map Number.negate

def shift : List Number → Option (List Number)
  | [] => some []
  | x :: xs => do
    let v ← ObjectBox.numeric false x half
    let tail ← shift xs
    return v :: tail

inductive Shifted : List Number → List Number → Prop where
  | nil : Shifted [] []
  | step : ObjectBox.numeric false x half = some y → Shifted xs ys →
      Shifted (x :: xs) (y :: ys)

theorem shifted (ok : shift xs = some ys) : Shifted xs ys := by
  induction xs generalizing ys with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨v,add,rest⟩ := bind_some_iff.mp ok
    obtain ⟨tail,mapped,eq⟩ := bind_some_iff.mp rest
    cases eq
    exact .step add (ih mapped)

theorem Shifted.length (ok : Shifted xs ys) : ys.length = xs.length := by
  induction ok with
  | nil => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

def generate (seeds : List Nat) : Option (List Number) := do
  let base := integers seeds
  let shifted ← shift base
  return base ++ shifted ++ [.negInfinity,.posInfinity,.nan]

def Generated (seeds : List Nat) (ns : List Number) :=
  ∃ ys, Shifted (integers seeds) ys ∧
    ns = integers seeds ++ ys ++ [.negInfinity,.posInfinity,.nan] ∧
    ns.length = (seeds.length + seeds.length) + (seeds.length + seeds.length) + 3

theorem generated (hit : generate xs = some ns) : Generated xs ns := by
  obtain ⟨ys,steps,eq⟩ := bind_some_iff.mp hit
  cases eq
  refine ⟨ys,shifted steps,rfl,?_⟩
  rw [List.length_append,List.length_append,(shifted steps).length]
  simp only [integers,List.length_append,List.length_map,List.length_cons,List.length_nil]

inductive Each {A : Type} (step : A → Prop) : List A → Prop where
  | done : Each step []
  | cons : step x → Each step xs → Each step (x :: xs)

theorem Each.mapProp {p q : A → Prop} (run : Each p xs) (act : ∀ x, p x → q x) :
    Each q xs := by
  induction run with
  | done => exact .done
  | cons first _ ih => exact .cons (act _ first) ih

theorem Each.checked {p : A → Prop} {b : A → Bool} (act : ∀ x, b x = true → p x)
    (ok : xs.all b = true) : Each p xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (act _ ok.1) (ih ok.2)

def acceptable (x : Number) : Bool :=
  small (truncate x) && match NumberText.render x with
    | some s => Objects.Strings.allowed s && decide (s.length ≤ 32)
    | none => false

def Valid (x : Number) := bounded (truncate x) ∧
  ∃ s, NumberText.render x = some s ∧ Text.Representable s ∧ s.length ≤ 32

theorem accepted (x : Number) (ok : acceptable x = true) : Valid x := by
  obtain ⟨bound,rest⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨small_iff.mp bound,?_⟩
  split at rest
  next s hit =>
    obtain ⟨allowed,short⟩ := (Bool.and_eq_true ..).mp rest
    exact ⟨s,hit,Objects.Strings.allowed_iff.mp allowed,of_decide_eq_true short⟩
  next => cases rest

def eligible (s : Text) := Objects.Strings.allowed s && decide (s.length ≤ limit)

theorem eligible_text (s : Text) (ok : eligible s = true) :
    Text.Representable s ∧ s.length ≤ limit := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp ok
  exact ⟨Objects.Strings.allowed_iff.mp a,of_decide_eq_true b⟩

end JsProof.Test262.StringSubstrGrid

import Test262IntlPluralTextRead
import Test262IntlPluralTextValue
import Test262IntlPluralExactCheck

/-!
One certificate per input numeral supplies seven positional representations and all whitespace variants of each. Quantified comparisons use the same initialized receiver for the Number baseline and all string arguments. The range theorem accepts either endpoint order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values Objects


open IntlPluralExact (Samples initializedAt ready)
open IntlLocaleRange (codec)
open Intl.PluralExact (Rules single double num)

def decimalText (n : Nat) := NumberText.spelling (.ofNat n)
def Form.string (n : Nat) : Form → Text
  | .decimal => decimalText n
  | .marked b upper => 48 :: (b.letter upper).toNat :: BigIntRadix.magnitude b.radix n

def row (n : Nat) := decide (n < 2^20) && guardBand n &&
  decide (NumberText.render (.ofNat n) = some (decimalText n)) &&
  forms.all (fun f => valid n (f.string n))

def supported : Option (List Nat) → Bool
  | none => true
  | some ws => !ws.isEmpty && ws.all NumericText.space

def verify (p : Program) :=
  IntlPluralExact.inputs p.samples && p.samples.numbers.all row && supported p.spaces

structure Represented (n : Nat) : Prop where
  base : ∀ b, UniqueRadix b n
  dec : NumberText.render (.ofNat n) = some (decimalText n)
  exact : ∀ f ∈ forms, valid n (f.string n) = true

theorem represented {n} (ok : row n = true) : Represented n := by
  rw [row,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,checked_all] at ok
  exact ⟨unique ok.1.1.1 ok.1.1.2,ok.1.2,ok.2⟩

def Same (ops : Strings.Ops Unit) (h : Heap Unit) (i n : Nat) (s : Text) :=
  ∀ rules : Rules,
    single rules (initializedAt i) ops h (.object i) (num n) =
      some (.normal (rules.cardinal (.ofNat n)),h) ∧
    select rules (initializedAt i) ops h i s = some (.normal (rules.cardinal (.ofNat n)),h)

def SameRange (ops : Strings.Ops Unit) (h : Heap Unit) (i n m : Nat) (s : Text) :=
  ∀ (rules : Rules) (p : ObjectId),
    let result := rules.range ⟨.integer (.ofNat n),.integer (.ofNat m)⟩
    double rules (initializedAt i) ops h (.object i) (num n) (num m) p =
      some (.normal result,h) ∧
    selectRange rules (initializedAt i) ops h i s (decimalText m) p = some (.normal result,h)

def Checks (p : Program) (n : Nat) (f : Form) (ops : Strings.Ops Unit) (h : Heap Unit) (i : Nat) :=
  match p.spaces with
  | none => ∀ m ∈ p.samples.numbers, SameRange ops h i n m (f.string n)
  | some ws => ws.isEmpty = false ∧ Same ops h i n (f.string n) ∧
      ∀ w ∈ ws, NumericText.space w = true ∧
        ∀ front back, Same ops h i n (pad (f.string n) w front back)

def Passed (p : Program) :=
  IntlPluralExact.Data p.samples ∧ ∀ n ∈ p.samples.numbers, Represented n ∧
    ∀ f ∈ forms, ∀ tag ∈ p.samples.locales, ∀ ops : Strings.Ops Unit,
      ops.codec = codec → ∀ h i, Checks p n f ops h i

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,checked_all] at ok
  have inputs := IntlPluralExact.data ok.1.1
  refine ⟨inputs,?_⟩
  intro n nIn
  have current := represented (ok.1.2 n nIn)
  refine ⟨current,?_⟩
  intro f fIn _ _ ops typed h i
  have good := current.exact f fIn
  have read := exact_plain good
  have arg := inputs.exactInputs n nIn ops typed h
  rw [Checks]
  cases eq : p.spaces with
  | none =>
    intro m mIn rules proto
    have input := inputs.exactInputs m mIn ops typed h
    have other := represented (ok.1.2 m mIn)
    have last : Exact (decimalText m) m := exact_plain (other.exact .decimal (.head _))
    exact ⟨Intl.PluralExact.sameRange (ready i) arg input rules proto false false,
      ranged (ready i) read last rules proto⟩
  | some ws =>
    have space := ok.2
    rw [eq,supported,Bool.and_eq_true,Bool.not_eq_true',checked_all] at space
    have same := Intl.PluralExact.same (ready i) arg
    refine ⟨space.1,fun rules => ⟨same rules false,selected (ready i) read rules⟩,?_⟩
    intro w wIn
    have blank := space.2 w wIn
    exact ⟨blank,fun front back rules => ⟨same rules false,
      selected (ready i) (exact_space good blank front back) rules⟩⟩


/- The replay elaborator can submit an independently checked proof for each row.
    It cannot skip a member, ignore the input order or change the tag list. -/
namespace Split
def claims (f : Nat → Bool) (xs : List Nat) := xs.all f = true

theorem nil (f : Nat → Bool) : claims f [] := rfl

theorem cons (f : Nat → Bool) (n : Nat) (xs : List Nat)
    (first : f n = true) (rest : claims f xs) : claims f (n::xs) := by
  change (f n && xs.all f) = true
  exact (Bool.and_eq_true _ _).mpr ⟨first,rest⟩

def simple (p : Program) :=
  !p.samples.locales.isEmpty && !p.samples.numbers.isEmpty &&
    p.samples.locales.all IntlPluralExact.tag && supported p.spaces

theorem finish (p : Program)
    (metaOK : simple p = true)
    (nums : claims IntlPluralExact.numeralOK p.samples.numbers)
    (accepted : claims row p.samples.numbers) : verify p = true := by
  rw [simple,Bool.and_eq_true] at metaOK
  rw [verify,IntlPluralExact.inputs,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨⟨metaOK.1,nums⟩,accepted⟩,metaOK.2⟩
end Split
end JsProof.Test262.IntlPluralText

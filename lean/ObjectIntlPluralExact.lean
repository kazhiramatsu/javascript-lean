import ObjectIntlMathRangeResult
import ObjectDateInstant

/-!
ECMA-402 (2026) 17.3.3–4, 17.5.2–4. Successful calls remember a single initialized receiver. The abstract data for it is arbitrary, with each finite decision a function of its exact mathematical input. Non-finite scalars have category other. No inversion of category labels is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PluralExact
open MathRange (Amount Category Pair Accepted Converted)
open Values (Number Text)

structure Rules where
  cardinal : Int → Category
  range : Pair → Category
  negativeZero : Category

def resolve (rules : Rules) : Amount → Category
  | .integer n => rules.cardinal n
  | .negativeZero => rules.negativeZero
  | .nan | .infinity _ => .other

variable {S : Type} {h : Heap S} {ops : Strings.Ops S} {slots : Slots}
    {i : ObjectId} {x y : Value} {a b : Amount}

def single (rules : Rules) (slots : Slots) (ops : Strings.Ops S) (h : Heap S)
    (self x : Value) : Option (Outcome S Category) :=
  enter slots Service.plural.name self [x] h fun _ vs t =>
    Outcome.after (MathRange.convert ops t (vs.headD .undef)) fun n u => some (.normal (resolve rules n),u)

def double (rules : Rules) (slots : Slots) (ops : Strings.Ops S) (h : Heap S)
    (self x y : Value) (p : ObjectId) : Option (Outcome S Category) :=
  MathRange.run .plural slots ops p h self x y (fun pair u => some (.normal (rules.range pair),u))

theorem scalar (ready : slots i Service.plural.name = true)
    (precise : Converted ops h x (.normal a,h)) (rules : Rules) :
    single rules slots ops h (.object i) x = some (.normal (resolve rules a),h) := by
  rw [single,accepts ready]
  change Outcome.after (MathRange.convert ops h x) _ = _
  rw [MathRange.convert_iff.mpr precise]; rfl

theorem interval (ready : slots i Service.plural.name = true)
    (given : Intl.Endpoints.missing x y = false)
    (left : Converted ops h x (.normal a,h))
    (right : Converted ops h y (.normal b,h))
    (valid : (a.bad || b.bad) = false) (rules : Rules) (p) :
    double rules slots ops h (.object i) x y p = some (.normal (rules.range ⟨a,b⟩),h) := by
  have arg : Accepted .plural slots ops h i x y a b h :=
    (MathRange.accepted_iff (m:=.plural) ready given left right).mpr valid
  exact arg Category p (fun pair u => some (.normal (rules.range pair),u))

def num (n : Nat) := Value.primitive (.number (.ofNat n))
def big (n : Nat) := Value.primitive (.big (.ofNat n))
def asValue (n : Nat) (integer : Bool) := if integer then big n else num n

def Exact (ops : Strings.Ops S) (h : Heap S) (n : Nat) : Prop :=
  Dates.Instant.big (.ofNat n) = some (.ofNat n) ∧
  ∀ integer, Converted ops h (asValue n integer) (.normal (.integer (.ofNat n)),h)

theorem number_bigint {n : Nat} (small : n ≤ 2^53)
    (numeral : Converted ops h (num n) (.normal (.integer (.ofNat n)),h)) :
    Exact ops h n := by
  constructor
  · change Dates.Instant.big (.ofInt (.ofNat n)) = _
    rw [Dates.Instant.big,Dates.from_exact (z:=.ofNat n) (show n ≤ 2^53 from small)]
  · intro integer
    cases integer
    · exact numeral
    · exact MathRange.big ops h _

def Agreement (slots : Slots) (i : ObjectId) (ops : Strings.Ops S) (h : Heap S) (n : Nat) :=
  ∀ rules isBig, single rules slots ops h (.object i) (asValue n isBig) =
    some (.normal (rules.cardinal (.ofNat n)),h)

def RangeAgreement (slots : Slots) (i : ObjectId) (ops : Strings.Ops S) (h : Heap S) (n m : Nat) :=
  ∀ rules p left right, double rules slots ops h (.object i) (asValue n left) (asValue m right) p =
    some (.normal (rules.range ⟨.integer (.ofNat n),.integer (.ofNat m)⟩),h)

theorem same (ready : slots i Service.plural.name = true) (exactN : Exact ops h n) :
    Agreement slots i ops h n :=
  fun rules kind => scalar ready (exactN.2 kind) rules

theorem sameRange (ready : slots i Service.plural.name = true) (start : Exact ops h n)
    (stop : Exact ops h m) : RangeAgreement slots i ops h n m := by
  intro rules p left right
  apply interval ready _ (start.2 left) (stop.2 right) rfl rules p
  cases left <;> cases right <;> rfl

end JsProof.Objects.Intl.PluralExact

import ObjectIntlNumberLimitsRound
import TextValue

/-!
ECMA-402 (2026) §§16.5.15–16. The Number overflow check applies
to the absolute mathematical value after StringIntlMV, even for
non-decimal strings. The direct BigInt path bypasses it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberLimits
open Values
open Test262.Decimal (Rounded maxValue)

inductive Spelling where
  | decimal | negative | hex | binary | octal
  deriving Lean.ToExpr, Repr, DecidableEq

def Spelling.negativeSign : Spelling → Bool
  | .negative => true
  | _ => false

inductive Magnitude where
  | exact (negative : Bool) (n : Nat)
  | infinity (negative : Bool)
  deriving Repr, DecidableEq

def constrain (neg : Bool) (n : Nat) (rounded : Number) : Magnitude :=
  if rounded = .posInfinity then .infinity neg
  else if rounded = .posZero then .exact neg 0
  else .exact neg n

/-- Permit even independent choices per call. The proof specializes to
one documented implementation-defined function of the mathematical input. -/
abbrev Decisions := Spelling → Side → Bool

def forMagnitude (choose : Nat → Bool) : Decisions := fun _ s => choose s.value

def value (policy : Decisions) (r : Spelling) (s : Side) :=
  constrain r.negativeSign s.value (Side.rounded (policy r s))

structure Converted (r : Spelling) (s : Side) (up : Bool) (v : Magnitude) : Prop where
  significant : Wide s.value
  rounded : ∃ x, Rounded false (option s.value up) 1 x ∧
    v = constrain r.negativeSign s.value x

theorem converted (policy : Decisions) (r s) : Converted r s (policy r s) (value policy r s) :=
  ⟨wide s,_,nearest s _,rfl⟩

theorem Converted.unique {policy : Decisions} {r s v}
    (ok : Converted r s (policy r s) v) : v = value policy r s := by
  obtain ⟨x,hx,eq⟩ := ok.rounded
  rw [eq,only hx]
  rfl

def bigint (neg : Bool) := Magnitude.exact neg Side.boundary.value

abbrev Renderer := Magnitude → Text

def Distinct (showText : Renderer) :=
  ∀ (neg : Bool) (s : Side),
    showText (.exact neg s.value) ≠ showText (.infinity neg)

def Compare (showText : Renderer) (v : Magnitude) (neg same : Bool) : Prop :=
  if same then showText v = showText (.infinity neg)
  else showText v ≠ showText (.infinity neg)

theorem direct {d : Renderer} (sep : Distinct d) (neg : Bool) :
    Compare d (bigint neg) neg false :=
  sep neg .boundary

def Holds (d : Renderer) (policy : Decisions) (r : Spelling) (s : Side) :=
  Compare d (value policy r s) r.negativeSign s.expected

theorem actual (policy : Decisions) (r s) :
    value policy r s =
      if policy r s then .infinity r.negativeSign else .exact r.negativeSign s.value := by
  rw [value]
  cases policy r s <;> rfl

theorem holds_iff {d : Renderer} (sep : Distinct d) (p : Decisions) (r s) :
    Holds d p r s ↔ p r s = s.expected := by
  rw [Holds,actual,Compare]
  cases choice : p r s
  · cases s with
    | boundary => exact ⟨fun a => False.elim (sep _ .boundary a),fun e => by cases e⟩
    | below => exact ⟨fun _ => rfl,fun _ => sep _ .below⟩
  · cases s with
    | boundary => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | below => exact ⟨fun a => False.elim (a rfl),fun e => by cases e⟩

def Complete (d : Renderer) (p : Decisions) : Prop :=
  (∀ b, Compare d (bigint b) b false) ∧ ∀ r s, Holds d p r s

theorem complete_iff {d : Renderer} (sep : Distinct d) (p : Decisions) :
    Complete d p ↔ ∀ r s, p r s = s.expected :=
  ⟨fun ok r s => (holds_iff sep p r s).mp (ok.2 r s),
    fun ok => ⟨direct sep,fun r s => (holds_iff sep p r s).mpr (ok r s)⟩⟩

theorem consistent_iff {d : Renderer} (sep : Distinct d) (choose : Nat → Bool) :
    Complete d (forMagnitude choose) ↔
      choose midpoint = true ∧ choose (midpoint-1) = false := by
  rw [complete_iff sep]
  exact ⟨fun h => ⟨h .decimal .boundary,h .decimal .below⟩,
    fun h _ s => by cases s;exact h.1;exact h.2⟩

def exactEdge (n : Nat) := decide (midpoint ≤ n)

theorem matchesExact {d} (sep : Distinct d) : Complete d (forMagnitude exactEdge) :=
  (consistent_iff sep exactEdge).mpr (by decide +kernel)

theorem lowFails {d} (sep : Distinct d) :
    ¬Holds d (forMagnitude (fun _ => false)) .decimal .boundary :=
  fun h => Bool.noConfusion ((holds_iff sep _ _ _).mp h)

theorem highFails {d} (sep : Distinct d) :
    Holds d (forMagnitude (fun _ => true)) .decimal .boundary ∧
      ¬Holds d (forMagnitude (fun _ => true)) .decimal .below :=
  ⟨(holds_iff sep _ _ _).mpr rfl,
    fun h => Bool.noConfusion ((holds_iff sep _ _ _).mp h)⟩

end JsProof.Objects.Intl.NumberLimits

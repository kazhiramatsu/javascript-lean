import ObjectIdentityCompare
import ObjectToDescriptor

/-! One explicitly branded [[IsHTMLDDA]] object. Its identity and
callability survive Boolean conversion. ECMAScript 2025 B.3.6 changes
ToBoolean, comparisons with null/undefined and typeof. It leaves
SameValue, IsNullish and all other objects alone. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HTMLDDA

def tagged (slot : ObjectId) (x : Value) : Bool := decide (x = .object slot)

def truth (slot : ObjectId) (x : Value) : Bool :=
  if tagged slot x then false else Properties.truthy x

def nullish : Value → Bool
  | .primitive p => p.nullish
  | _ => false

/-- IsLooselyEqual against either null or undefined. -/
def looselyNull (slot : ObjectId) (x : Value) := nullish x || tagged slot x

/-- The argument is the ordinary typeof result for this resolved value. -/
def typeName (slot : ObjectId) (x : Value) (ordinary : String) :=
  if tagged slot x then "undefined" else ordinary

/-- The supported host calls. The named-item overload is deliberately
outside the model even when a host might return null there too. -/
def call {S : Type} (h : Heap S) : List Value → Option (Outcome S Value)
  | [] | .primitive .undef :: _ | .primitive (.text []) :: _ =>
    some (.normal (.primitive .null),h)
  | _ => none

theorem tag_iff (s x) : tagged s x = true ↔ x = .object s :=
  decide_eq_true_eq.to_iff

theorem converted (s : ObjectId) : truth s (.object s) = false := by
  unfold truth
  rw [ite_eq_left ((tag_iff s _).mpr rfl)]

theorem ordinary {s x} (h : x ≠ .object s) : truth s x = Properties.truthy x := by
  unfold truth
  exact ite_eq_right (fun e => h ((tag_iff _ _).mp e))

theorem other {s i : ObjectId} (h : i ≠ s) : truth s (.object i) = true :=
  ordinary (fun e => h (Value.object.inj e))

theorem primitive (s p) : truth s (.primitive p) = p.truth := rfl

theorem looselyNull_iff (s x) :
    looselyNull s x = true ↔ x = .undef ∨ x = .primitive .null ∨ x = .object s := by
  rw [looselyNull,Bool.or_eq_true,tag_iff]
  cases x with
  | primitive p => cases p <;> simp [nullish,Values.Datum.nullish,Value.undef]
  | object i => simp [nullish,Value.undef]
  | symbol i => simp [nullish,Value.undef]

theorem distinction (s : ObjectId) :
    looselyNull s (.object s) = true ∧ nullish (.object s) = false ∧
    Identity.same (.object s) .undef = false ∧
    Identity.same (.object s) (.primitive .null) = false ∧
    typeName s (.object s) "function" = "undefined" := by
  refine ⟨(looselyNull_iff _ _).mpr (.inr (.inr rfl)),rfl,rfl,rfl,?_⟩
  unfold typeName
  exact ite_eq_left ((tag_iff s _).mpr rfl)

theorem supported_calls {S} (h : Heap S) (more : List Value) :
    call h [] = some (.normal (.primitive .null),h) ∧
    call h (.undef :: more) = some (.normal (.primitive .null),h) ∧
    call h (.primitive (.text []) :: more) = some (.normal (.primitive .null),h) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.HTMLDDA

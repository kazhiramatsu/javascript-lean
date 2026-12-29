import ObjectHTMLDDA
import ObjectArraySearchProbe

/-! ECMAScript 2025 §§7.2.10–14, 13.13–15, B.3.6. Ordinary strict
equality uses the indexOf comparison. The loose comparison fragment
covers null/undefined in either position and equal ECMAScript types.
Other mixed pairs, including object-to-primitive, are unresolved. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HTMLDDA

def strict (x y : Value) := ArraySearch.equal .indexOf x y

def homogeneous : Value → Value → Bool
  | .object _,.object _ | .symbol _,.symbol _
  | .primitive (.flag _),.primitive (.flag _)
  | .primitive (.text _),.primitive (.text _)
  | .primitive (.number _),.primitive (.number _)
  | .primitive (.big _),.primitive (.big _) => true
  | _,_ => false

def loose (s : ObjectId) (x y : Value) : Option Bool :=
  if nullish x then some (looselyNull s y)
  else if nullish y then some (looselyNull s x)
  else if homogeneous x y then some (strict x y)
  else none

theorem nullish_pair (s : ObjectId) :
    loose s (.object s) .undef = some true ∧
    loose s .undef (.object s) = some true ∧
    loose s (.object s) (.primitive .null) = some true ∧
    loose s (.primitive .null) (.object s) = some true := by
  have ok := (distinction s).1
  change some (looselyNull s (.object s)) = some true ∧
    some (looselyNull s (.object s)) = some true ∧
    some (looselyNull s (.object s)) = some true ∧
    some (looselyNull s (.object s)) = some true
  rw [ok]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem strict_pair (s : ObjectId) :
    strict (.object s) .undef = false ∧ strict .undef (.object s) = false ∧
    strict (.object s) (.primitive .null) = false ∧
    strict (.primitive .null) (.object s) = false := ⟨rfl,rfl,rfl,rfl⟩

theorem objects (s i j : ObjectId) :
    loose s (.object i) (.object j) = some (strict (.object i) (.object j)) ∧
    (strict (.object i) (.object j) = true ↔ i = j) := by
  refine ⟨rfl,?_⟩
  change decide (Value.object i = .object j) = true ↔ i = j
  rw [decide_eq_true_eq,Value.object.injEq]

inductive Gate where
  | andThen | orElse | coalesce
  deriving Repr, Lean.ToExpr

def demand (s : ObjectId) (x : Value) : Gate → Bool
  | .andThen => truth s x
  | .orElse => !truth s x
  | .coalesce => nullish x

theorem branded_demand (s : ObjectId) :
    demand s (.object s) .andThen = false ∧
    demand s (.object s) .orElse = true ∧
    demand s (.object s) .coalesce = false := by
  exact ⟨converted _,by rw [demand,converted];rfl,rfl⟩

theorem nullish_coalesce (s x) :
    demand s x .coalesce = true ↔ x = .undef ∨ x = .primitive .null := by
  cases x with
  | primitive p => cases p <;> simp [demand,nullish,Values.Datum.nullish,Value.undef]
  | object i => simp [demand,nullish,Value.undef]
  | symbol i => simp [demand,nullish,Value.undef]

end JsProof.Objects.HTMLDDA

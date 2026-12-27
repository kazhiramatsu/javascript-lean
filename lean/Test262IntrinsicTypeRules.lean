import Test262IntrinsicTypeSites

/-!
ECMA-262 (2025) §§7.2.3, 13.5.3 and 18. On resolved references,
typeof inspects [[Call]], not [[Construct]] or whether invoking the
function would throw. Reading length uses ordinary [[Get]] and the
function's own descriptor. No HTMLDDA objects occur in this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (HasSlot slot Reads Published)
abbrev Callability := ObjectId → Bool
variable {S : Type}

def typeOf (calls : Callability) : V → V
  | .primitive .undef => str "undefined"
  | .primitive .null => str "object"
  | .primitive (.flag _) => str "boolean"
  | .primitive (.big _) => str "bigint"
  | .primitive (.text _) => str "string"
  | .primitive (.number _) => str "number"
  | .symbol _ => str "symbol"
  | .object i => if calls i then str "function" else str "object"

inductive Resolves (h : Heap S) (gl : ObjectId) : Path → V → Prop where
  | global : Reads h gl (key name) v → Resolves h gl (.global name) v
  | field : Reads h gl (key name) (.object i) → Reads h i (key k) v →
      Resolves h gl (.field name k) v
  | member : Reads h gl (key name) (.object i) → Reads h i (key "prototype") (.object j) →
      Reads h j (key k) v → Resolves h gl (.member name k) v

inductive Live (h : Heap S) (gl : ObjectId) (calls : Callability) : Shape → V → Prop where
  | function : i ≠ gl → calls i = true →
      HasSlot h i (key "length") (.data (num n) false false true) →
      Live h gl calls (.function n) (.object i)
  | object : i ≠ gl → calls i = false → h.node i = some o →
      Live h gl calls .object (.object i)
  | symbol : Live h gl calls .symbol (.symbol i)
  | numeric : Live h gl calls (.numeric p) (.primitive (.number p.value))

inductive Observed (h : Heap S) (calls : Callability) : Probe → V → V → Prop where
  | typeOf : IntrinsicType.typeOf calls v = u → Observed h calls .typeOf v u
  | arity : Reads h i (key "length") u → Observed h calls .arity (.object i) u

variable {h t : Heap S} {gl : ObjectId} {calls : Callability}
  {k : Key} {v u : V} {s : Shape} {probe : Probe}

theorem Live.after (live : Live h gl calls s v) (pub : Published h t gl k u) :
    Live t gl calls s v := by
  cases live with
  | function diff call slot =>
    obtain ⟨o,node,own⟩ := slot
    exact .function diff call ⟨o,pub.frame diff node,own⟩
  | object diff call node => exact .object diff call (pub.frame diff node)
  | symbol => exact .symbol
  | numeric => exact .numeric

theorem Live.observed (live : Live h gl calls s v) (eq : s.answer probe = some u) :
    Observed h calls probe v u := by
  cases probe with
  | typeOf =>
    apply Observed.typeOf
    cases live with
    | function _ call _ => cases eq; rw [typeOf,call]; rfl
    | object _ call _ => cases eq; rw [typeOf,call]; rfl
    | symbol => cases eq; rfl
    | numeric => cases eq; rfl
  | arity =>
    cases live with
    | function _ _ slot => cases eq; exact .arity slot.read
    | _ => cases eq

theorem not_nan (p : Constants.Positive) : p.value ≠ Number.nan := by
  cases p <;> decide +kernel

theorem Live.not_nan (live : Live h gl calls s v) (constant : s.constant = true) :
    v ≠ .primitive (.number .nan) := by
  cases live with
  | @numeric p =>
    intro eq
    exact IntrinsicType.not_nan p (Datum.number.inj (Objects.Value.primitive.inj eq))
  | _ => cases constant
end JsProof.Test262.IntrinsicType

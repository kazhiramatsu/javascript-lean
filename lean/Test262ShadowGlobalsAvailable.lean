import Test262ShadowGlobalsDelete
import Test262Reflexivity

/-!
Global binding visibility, own properties and a lexical proof for each
cooked interpolation. The two filters preserve order and multiplicity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

/-- §19 global value properties, functions, constructors and other objects.
The outer host can expose a subset, including omission of SharedArrayBuffer. -/
def catalogue : List Text :=
  ["globalThis", "Infinity", "NaN", "undefined", "eval", "isFinite", "isNaN",
   "parseFloat", "parseInt", "decodeURI", "decodeURIComponent", "encodeURI",
   "encodeURIComponent", "AggregateError", "Array", "ArrayBuffer", "BigInt",
   "BigInt64Array", "BigUint64Array", "Boolean", "DataView", "Date", "Error",
   "EvalError", "FinalizationRegistry", "Float16Array", "Float32Array",
   "Float64Array", "Function", "Int8Array", "Int16Array", "Int32Array", "Map",
   "Number", "Object", "Promise", "Proxy", "RangeError", "ReferenceError", "RegExp",
   "Set", "SharedArrayBuffer", "String", "Symbol", "SyntaxError", "TypeError",
   "Uint8Array", "Uint8ClampedArray", "Uint16Array", "Uint32Array", "URIError",
   "WeakMap", "WeakRef", "WeakSet", "Atomics", "JSON", "Math", "Reflect"].map ascii

def headText := ascii "Object.prototype.hasOwnProperty.call(globalThis, '"
def endText := ascii "')"

def quotedName (k : Text) : Bool :=
  decide (Text.quoted '\'' ((k ++ endText).map Char.ofNat) = some (k,[')']))

theorem quoted_names : catalogue.all quotedName = true := by kernel_rfl

/-- Substitution does not introduce escapes, quotes or a second expression. -/
theorem splice (member : k ∈ catalogue) :
    Text.Characters '\'' ((k ++ endText).map Char.ofNat) k [')'] := by
  have aux : ∀ (xs : List Text), xs.all quotedName = true → k ∈ xs → quotedName k = true := by
    intro xs
    induction xs with
    | nil => intro _ hit;cases hit
    | cons x xs ih =>
      intro valid hit
      rw [List.all_cons] at valid
      obtain ⟨head,tail⟩ := Bool.and_eq_true _ _ |>.mp valid
      cases hit with
      | head => exact head
      | tail _ found => exact ih tail found
  have read := of_decide_eq_true (aux catalogue quoted_names member)
  exact (Text.quoted_iff.mp read).2

def own (o : Object) (k : Text) := (o.own (.string k)).isSome

/-- Exposure is a host parameter. Require an inner own binding for each
included outer property, without requiring the same constructor identity. -/
def Retains (o : Object) (visible : Text → Bool) (keys : List Text) :=
  ∀ k ∈ keys, visible k = true → ∃ d, o.own (.string k) = some d

theorem filters {o : Object} {visible keys} (host : Retains o visible keys) :
    (keys.filter visible).filter (own o) = keys.filter visible := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    have later := ih fun q mem => host q (.tail _ mem)
    rw [List.filter_cons]
    cases seen : visible k with
    | false => exact later
    | true =>
      obtain ⟨d,prop⟩ := host k (.head _) seen
      have has : own o k = true := by unfold own; rw [prop]; rfl
      change (k :: ks.filter visible).filter (own o) = _
      rw [List.filter_cons,has,later]

theorem lost_head {o : Object} {visible : Text → Bool} {k : Text}
    (seen : visible k = true) (gone : o.own (.string k) = none) :
    ([k].filter visible).filter (own o) ≠ [k].filter visible := by
  have miss : own o k = false := by unfold own; rw [gone]; rfl
  rw [List.filter_cons,seen]
  change [k].filter (own o) ≠ [k]
  rw [List.filter_cons,miss]
  intro wrong
  cases wrong

end JsProof.Test262.ShadowGlobals

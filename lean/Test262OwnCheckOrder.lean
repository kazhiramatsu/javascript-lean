import Test262OwnCheckSyntax

/-!
ECMA-262 (2025) §§20.1.2.14, 20.1.3.2, 20.1.3.4. The static function
boxes first. Both prototype functions obtain the property key first.
The generic calculus takes an arbitrary implementation of the conversion hooks.
Only ordinary objects with a represented own slot, plus nullish receivers, are covered.
A missing slot is represented exactly on every permitted key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Probe
open Conversion

variable {S A B : Type}

abbrev Action (S A : Type) := Option (Outcome S A)

def via (start : Action S A) (step : A → Heap S → Action S B) : Action S B :=
  start.bind fun first => Outcome.bind first step

inductive Link (first : Outcome S A → Prop) (next : A → Heap S → Outcome S B → Prop) :
    Outcome S B → Prop where
  | typeError : first (.typeError,h) → Link first next (.typeError,h)
  | thrown : first (.throwValue x,h) → Link first next (.throwValue x,h)
  | normal : first (.normal a,h) → next a h out → Link first next out

theorem via_iff {start : Action S A} {step : A → Heap S → Action S B}
    {first : Outcome S A → Prop} {next : A → Heap S → Outcome S B → Prop}
    (left : ∀ {u}, start = some u ↔ first u)
    (right : ∀ {x h u}, step x h = some u ↔ next x h u)
    {out} : via start step = some out ↔ Link first next out := by
  constructor
  · intro ok
    rw [via] at ok
    obtain ⟨⟨c,h⟩,source,rest⟩ := unpack ok
    cases c with
    | typeError => cases rest; exact .typeError (left.mp source)
    | throwValue v => cases rest; exact .thrown (left.mp source)
    | normal x => exact .normal (left.mp source) (right.mp rest)
  · intro proof
    cases proof with
    | typeError p | thrown p => rw [via,left.mpr p]; rfl
    | normal p q => rw [via,left.mpr p]; exact right.mpr q

def box (h : Heap S) : V → Action S ObjectId
  | .object i => some (.normal i,h)
  | .primitive .null | .primitive .undef => some (.typeError,h)
  | _ => none

inductive Boxed (h : Heap S) : V → Outcome S ObjectId → Prop where
  | obj : Boxed h (.object i) (.normal i,h)
  | null : Boxed h (.primitive .null) (.typeError,h)
  | undef : Boxed h .undef (.typeError,h)

def asKey (v : V) (h : Heap S) : Action S Key :=
  match v with
  | .symbol i => some (.normal (.symbol i),h)
  | .primitive (.text t) => some (.normal (.string t),h)
  | _ => none

inductive IsKey : V → Heap S → Outcome S Key → Prop where
  | symbol : IsKey (.symbol i) h (.normal (.symbol i),h)
  | text : IsKey (.primitive (.text t)) h (.normal (.string t),h)

def toKey (ops : Operations S) (sym : SymbolId) (h : Heap S) (v : V) : Action S Key :=
  via (Exotic.run ops sym h (some .string) v) asKey

def Keyed (ops : Operations S) (sym : SymbolId) (h : Heap S) (v : V) :=
  Link (Exotic.Converts ops sym h (some .string) v) IsKey

-- An intrinsic may be represented only on a closed projection of its keys.
abbrev Visible := ObjectId → Key → Bool

def answer (api : API) : Option Descriptor → Bool
  | none => false
  | some d => match api with
    | .propertyIsEnumerable => d.enumerable
    | _ => true

def inspect (visible : Visible) (api : API) (i : ObjectId) (k : Key) (h : Heap S) :
    Option (Outcome S V) := do
  guard (visible i k)
  let obj ← h.node i
  return (.normal (flag (answer api (obj.own k))),h)

def Inspected (visible : Visible) (api : API) (i : ObjectId) (k : Key) (h : Heap S)
    (out : Outcome S V) : Prop :=
  visible i k = true ∧ ∃ o, h.node i = some o ∧
    out = (.normal (flag (answer api (o.own k))),h)

def run (ops : Operations S) (sym : SymbolId) (visible : Visible)
    (api : API) (recv input : V) (h : Heap S) : Action S V :=
  match api with
  | .hasOwn =>
    via (box h recv) fun i t =>
      via (toKey ops sym t input) fun k u => inspect visible api i k u
  | _ =>
    via (toKey ops sym h input) fun k t =>
      via (box t recv) fun i u => inspect visible api i k u

def Checked (ops : Operations S) (sym : SymbolId) (visible : Visible)
    (api : API) (recv input : V) (h : Heap S) : Outcome S V → Prop :=
  match api with
  | .hasOwn =>
    Link (Boxed h recv) fun i t =>
      Link (Keyed ops sym t input) fun k u => Inspected visible api i k u
  | _ =>
    Link (Keyed ops sym h input) fun k t =>
      Link (Boxed t recv) fun i u => Inspected visible api i k u
end Probe
end JsProof.Test262.OwnCheck

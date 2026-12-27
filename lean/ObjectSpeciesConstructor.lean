import ObjectOutcomeTrace
import ObjectStringConversion

/-! ECMA-262 (2025) §7.3.22 SpeciesConstructor. Look up constructor,
then @@species on the returned object. Null is an error in the first
position and selects the default constructor in the second position.
Constructor selection never invokes the chosen constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.SpeciesConstructor
open Outcome (after Follows)

def ctorKey := Key.string [99,111,110,115,116,114,117,99,116,111,114]

structure Ops (S : Type) where
  intrinsic : ObjectId
  species : SymbolId
  getter : Calls S
  fuel : Nat
  constructible : Heap S → ObjectId → Bool

variable {S : Type}

def finish (ops : Ops S) (v : Value) (h : Heap S) : Outcome S ObjectId :=
  match v with
  | .primitive .null | .primitive .undef => (.normal ops.intrinsic,h)
  | .object i => if ops.constructible h i then (.normal i,h) else (.typeError,h)
  | _ => (.typeError,h)

def inspect (ops : Ops S) (v : Value) (h : Heap S) : Option (Outcome S ObjectId) :=
  match v with
  | .primitive .undef => some (.normal ops.intrinsic,h)
  | .object i =>
    after (get ops.getter h i (.symbol ops.species) (.object i) ops.fuel)
      fun value t => some (finish ops value t)
  | _ => some (.typeError,h)

inductive Inspected (ops : Ops S) : Value → Heap S → Outcome S ObjectId → Prop where
  | absent : Inspected ops .undef h (.normal ops.intrinsic,h)
  | badPrimitive : d ≠ Values.Datum.undef → Inspected ops (.primitive d) h (.typeError,h)
  | badSymbol : Inspected ops (.symbol sym) h (.typeError,h)
  | property : Follows (Get ops.getter h i (.symbol ops.species) (.object i) ops.fuel)
      (fun val t out => finish ops val t = out) out →
      Inspected ops (.object i) h out

variable {ops : Ops S} {h t : Heap S} {i j : ObjectId}

theorem inspect_iff :
    inspect ops v h = some out ↔ Inspected ops v h out := by
  constructor
  · intro ok
    cases v with
    | symbol => cases ok;exact .badSymbol
    | primitive d =>
      cases d <;> cases ok
      · exact .absent
      all_goals exact .badPrimitive (by intro eq;cases eq)
    | object i =>
      exact .property ((Outcome.after_iff (fun _ => get_iff.symm)
        (fun _ _ => ⟨Option.some.inj,congrArg some⟩)).mp ok)
  · intro ok
    cases ok with
    | absent | badSymbol => rfl
    | @badPrimitive d _ no => cases d <;> first | rfl | exact False.elim (no rfl)
    | property read =>
      exact (Outcome.after_iff (fun _ => get_iff.symm)
        (fun _ _ => ⟨Option.some.inj,congrArg some⟩)).mpr read

def run (ops : Ops S) (h : Heap S) (i : ObjectId) :=
  after (get ops.getter h i ctorKey (.object i) ops.fuel) (inspect ops)

def Selected (ops : Ops S) (h : Heap S) (i : ObjectId) :=
  Follows (Get ops.getter h i ctorKey (.object i) ops.fuel) (Inspected ops)

theorem run_iff : run ops h i = some out ↔ Selected ops h i out :=
  Outcome.after_iff (fun _ => get_iff.symm) (fun _ _ => inspect_iff)

theorem unique (a : Selected ops h i x) (b : Selected ops h i y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem null_constructor (ops : Ops S) (h : Heap S) :
    inspect ops (.primitive .null) h = some (.typeError,h) := rfl

theorem null_species (ops : Ops S) (h : Heap S) :
    finish ops (.primitive .null) h = (.normal ops.intrinsic,h) := rfl

theorem constructor (yes : ops.constructible h j = true) :
    finish ops (.object j) h = (.normal j,h) := by rw [finish,ite_eq_left yes]

theorem invalid (no : ops.constructible h j = false) :
    finish ops (.object j) h = (.typeError,h) := by rw [finish,no];rfl

theorem custom (first : Get ops.getter h i ctorKey (.object i) ops.fuel (.normal (.object j),t))
    (second : Get ops.getter t j (.symbol ops.species) (.object j) ops.fuel (.normal (.object k),u))
    (yes : ops.constructible u k = true) : Selected ops h i (.normal k,u) :=
  .normal first (.property (.normal second (constructor yes)))

end JsProof.Objects.SpeciesConstructor

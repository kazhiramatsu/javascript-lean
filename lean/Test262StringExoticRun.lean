import Test262StringExoticKey

/-! A single global String binding, an optional creation of a fresh
ordinary field, and a nonempty sequence of assertions. The descriptor
probe is only admitted on objects. Probes of immutable indices preserve
the heap, so subsequent observations see the same state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringExotic
open Values Objects
open BoxedBrand (Receiver World State freshId)

structure Setup where
  construct : Bool
  text : Text
  write : Option (Text × Datum)
  deriving Repr, Lean.ToExpr

def Setup.after (p : Setup) : World :=
  match p.write with
  | none => heap p.text
  | some (key,d) => (heap p.text).setNode freshId
    ((Receiver.string p.text).node.put (.string key) (.fresh (.primitive d)))

def Setup.ready (p : Setup) : Bool :=
  (Receiver.string p.text).valid && match p.write with
  | none => true
  | some (name,_) =>
    p.construct && DescriptorScripts.freshField name &&
      decide ((Receiver.string p.text).node.own (.string name) = none) &&
      decide (search (heap p.text) freshId (.string name) 3 = some none)

def Setup.Stored (p : Setup) :=
  match p.write with
  | none => p.after = heap p.text
  | some (name,d) =>
    p.construct = true ∧ DescriptorScripts.freshField name = true ∧
    (∀ call : Calls State, Objects.Set call (heap p.text) freshId (.string name)
      (.primitive d) (.object freshId) 3 (.normal true,p.after)) ∧
    ∃ o : Object, p.after.node freshId = some o ∧ o.own (.string name) = some (Descriptor.fresh (.primitive d))

theorem stored {p : Setup} (ok : p.ready = true) : Created p.text ∧ p.Stored := by
  rw [Setup.ready,Bool.and_eq_true] at ok
  have made := created ok.1
  refine ⟨made,?_⟩
  obtain ⟨_,ready⟩ := ok
  rw [Setup.Stored,Setup.after]
  cases w : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨name,d⟩ := pair
    rw [w] at ready
    dsimp only at ready
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ready
    obtain ⟨⟨⟨obj,safe⟩,absent⟩,miss⟩ := ready
    refine ⟨obj,safe,?_,_,Heap.node_setNode made.lookup _,Object.own_put _ _ _⟩
    exact fun _ => ⟨_,search_iff.mpr (of_decide_eq_true miss),
      .absent (.create made.lookup (of_decide_eq_true absent) rfl)⟩

inductive Assertion where
  | same (subscript : Subscript) (expected : Datum)
  | verify (name : Text) (writable enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr

def probeUnit (s name : Text) : Option Nat :=
  match StringIndex.property s (.string name) with
  | some (.data (.primitive (.text [u])) false true false) => some u
  | _ => none

theorem has_unit {s name} (made : Created s) (ok : (probeUnit s name).isSome = true) :
    ∃ u, Probed s name u := by
  cases found : StringIndex.property s (.string name) with
  | none => rw [probeUnit,found] at ok;cases ok
  | some d =>
    obtain ⟨u,_,rfl⟩ := StringIndex.code_unit made.valid made.size found
    exact ⟨_,probe made found⟩

def Assertion.check (p : Setup) : Assertion → Bool
  | .same q d =>
    match q.key with
    | none => false
    | some name => decide (read p.after (.string name) = some (.primitive d))
  | .verify name w e c =>
    p.construct && p.write.isNone && !w && e && !c && (probeUnit p.text name).isSome

def Assertion.Observed (p : Setup) : Assertion → Prop
  | .same q d =>
    ∃ name, Resolves q name ∧ ∀ call : Calls State,
      Get call p.after freshId (.string name) (receiver p.text p.construct)
        3 (.normal (.primitive d),p.after)
  | .verify name w e c =>
    p.construct = true ∧ p.after = heap p.text ∧ w = false ∧ e = true ∧ c = false ∧
      ∃ u, Probed p.text name u

theorem observed {p : Setup} (made : Created p.text) (a : Assertion)
    (ok : a.check p = true) : a.Observed p := by
  cases a with
  | same q d =>
    rw [Assertion.check] at ok
    cases key : q.key with
    | none => rw [key] at ok;cases ok
    | some name =>
      rw [key] at ok
      exact ⟨_,resolves key,fun call => reads (of_decide_eq_true ok) call _⟩
  | verify name w e c =>
    rw [Assertion.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨obj,empty⟩,nw⟩,vis⟩,nc⟩,unit⟩ := ok
    refine ⟨obj,?_,nw,vis,nc,has_unit made unit⟩
    rw [Setup.after,Option.isNone_iff_eq_none.mp empty]

structure Program where
  setup : Setup
  tests : List Assertion
  deriving Repr, Lean.ToExpr

def helper : Assertion → Bool
  | .verify .. => true
  | .same .. => false

def check (helpers : Bool) (p : Program) :=
  (p.tests.any helper == helpers) && !p.tests.isEmpty && p.setup.ready &&
    p.tests.all (Assertion.check p.setup)

structure Verified (helpers : Bool) (p : Program) : Prop where
  includeMatched : p.tests.any helper = helpers
  present : p.tests.isEmpty = false
  createdObject : Created p.setup.text
  initialized : p.setup.Stored
  tested : BigIntMethod.Visits (Assertion.Observed p.setup) p.tests

theorem verified {helpers p} (ok : check helpers p = true) : Verified helpers p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨inc,nonempty⟩,ready⟩,tests⟩ := ok
  obtain ⟨made,initialized⟩ := stored ready
  exact ⟨eq_of_beq inc,nonempty,made,initialized,BigIntMethod.all (observed made) tests⟩

end JsProof.Test262.StringExotic

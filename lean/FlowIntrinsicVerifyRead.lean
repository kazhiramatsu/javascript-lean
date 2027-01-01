import FlowIntrinsicChecks
import Test262IntrinsicVerify

/-!
Resolve holder and key before fetching a property. A computed Symbol
key is read on the same heap after the prototype. The result must be
a symbol and its identity is carried into the key check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicVerifyComposition
open Objects IntrinsicVerify IntrinsicPlans
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {r : Layout S} {p : IntrinsicVerify.Program} {s : Site}
  {h t u : Heap S} {i : ObjectId} {k : Key} {v x : V}
  {target : Target} {call : Calls S}

open IntrinsicTypeComposition (resolve)

def symbolKey (gl : ObjectId) (name : String) (k : Key) : Code S Unit :=
  (resolve gl (.field "Symbol" name)).bind fun
    | .symbol id => ensure (decide (k = .symbol id))
    | _ => .blocked "expected a well-known symbol"

theorem symbol_checked (gl : ObjectId) (name : String) (k : Key) :
    Checks h (symbolKey gl name k) (∃ id,
      IntrinsicType.Resolves h gl (.field "Symbol" name) (.symbol id) ∧ k = .symbol id) := by
  intro t
  rw [symbolKey,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,got,last⟩
    obtain ⟨seen,rfl⟩ := IntrinsicTypeComposition.resolve_iff.mp got
    cases v with
    | object | primitive => cases last
    | symbol id =>
      obtain ⟨ok,eq⟩ := ensure_iff.mp last
      exact ⟨⟨_,seen,of_decide_eq_true ok⟩,eq⟩
  · rintro ⟨⟨_,seen,ok⟩,eq⟩
    exact ⟨_,_,IntrinsicTypeComposition.resolve_iff.mpr ⟨seen,rfl⟩,
      ensure_iff.mpr ⟨decide_eq_true ok,eq⟩⟩

def bound (r : Layout S) : Target → Code S Unit
  | .path (.global name) =>
    seq (ensure (decide (r.global = r.base))) (ensure (decide (r.property = key name)))
  | .path (.field name k) =>
    seq (equal r.global (key name) (.object r.base)) (ensure (decide (r.property = key k)))
  | .path (.member name k) =>
    seq (expect (resolve r.global (.field name "prototype")) (.object r.base))
      (ensure (decide (r.property = key k)))
  | .symbolic name k =>
    seq (expect (resolve r.global (.field name "prototype")) (.object r.base))
      (symbolKey r.global k r.property)

theorem bound_checked (r : Layout S) (target : Target) :
    Checks r.heap (bound r target) (target.Bound r) := by
  cases target with
  | path path =>
    cases path with
    | global name =>
      exact Checks.both (Checks.test (r.global = r.base)) (Checks.test (r.property = key name))
    | field name k =>
      exact Checks.both (Checks.get r.global (key name) (.object r.base))
        (Checks.test (r.property = key k))
    | member name k =>
      exact Checks.both (Checks.resolve r.global (.field name "prototype") (.object r.base))
        (Checks.test (r.property = key k))
  | symbolic name k =>
    exact Checks.both (Checks.resolve r.global (.field name "prototype") (.object r.base))
      (symbol_checked r.global k r.property)

def reference (r : Layout S) (target : Target) : Code S Unit :=
  seq (bound r target) (equal r.base r.property r.value)

theorem reference_checked (r : Layout S) (target : Target) :
    Checks r.heap (reference r target) (r.Read target) :=
  Checks.both (bound_checked r target) (Checks.get _ _ _)

end JsProof.Test262.IntrinsicVerifyComposition

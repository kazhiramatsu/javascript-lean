import Test262IntlBrand
import FlowClassLinearGuard

/-!
A read that must produce a specific object for every implementation
of getter calls forces the located descriptor to hold a data value.
Instantiate the universal property at an implementation that throws.
The claim would fail for an expected value of undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.InvalidReceiver
open Test262 Test262.IntlBrand Objects Objects.Iteration
open GeneratorMeta (key str V)
open Flow (Runs)
open Flow.Linear (Code machine insist insisting)
variable {site : IntlBrand.Site} {slots : Objects.Intl.Slots}
  {s t u : Heap Unit} {strict years : Bool} {self : V} {x : IntlBrand.Input}
  {p : IntlBrand.Program} {src : String}

theorem object_iff {S : Type} {h : Heap S} {i j : ObjectId} {k : Key} :
    Indexed.read h i k = some (.object j) ↔
    ∀ call : Calls S, Get call h i k (.object i) h.nodes.length (.normal (.object j),h) := by
  constructor
  · exact fun seen call => Indexed.get_data seen call
  · intro all
    obtain ⟨found,search,read⟩ := all (fun _ _ _ heap => (.typeError,heap))
    apply Assign.bind_some_iff.mpr
    refine ⟨found,search.run,?_⟩
    cases found with
    | none => cases read
    | some loc =>
      obtain ⟨owner,d⟩ := loc
      cases d with
      | data => cases read; rfl
      | accessor get => cases get <;> cases read

theorem loaded : loads site s = true ↔ IntlBrand.Loaded site s := by
  constructor
  · exact IntlBrand.loaded
  · intro all
    rw [loads,Bool.and_eq_true]
    refine ⟨?_,decide_eq_true (object_iff.mpr (fun call => (all call).2))⟩
    cases get : site.getter with
    | false => rfl
    | true => exact decide_eq_true (object_iff.mpr fun call => (all call).1 get)

theorem available : x.available site s = true ↔ x.Readable site s := by
  constructor
  · exact readable
  · intro all
    cases x with
    | constructor => exact decide_eq_true (object_iff.mpr fun call => (all call).1 (.inl rfl))
    | prototype =>
      rw [IntlBrand.Input.available,prototypeRead,Bool.and_eq_true]
      exact ⟨decide_eq_true (object_iff.mpr fun call => (all call).1 (.inr rfl)),
        decide_eq_true (object_iff.mpr fun call => (all call).2 rfl)⟩
    | _ => rfl

end JsProof.JSCert.Registered.InvalidReceiver

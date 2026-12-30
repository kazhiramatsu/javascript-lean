import ObjectArrayDenseTrace

/-!
Positive forEach checks over ordinary immutable array literals.
The theorem quantifies over the surrounding heap, callback identity,
array identity and prototype. Each successful callback has a separate
per-row obligation in addition to the exact ordered visit trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
open ArrayCallback Dense

def every (xs : List Value) (valid : Value → Bool) :=
  !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all valid

structure Each (xs : List Value) (valid : Value → Bool) (P : Value → Prop) : Prop where
  active : xs.isEmpty = false
  literal : ∀ p, Arrays.literal p (xs.map some) = some (buffer p xs)
  trace : ∀ {S : Type} {h : Heap S} {i p} (call : Calls S) (fn : ObjectId),
    h.node i = some (buffer p xs) →
    Executes (ops call fn valid) h (request i fn) ⟨.normal .undef,h,events i fn 0 xs⟩
  rows : ∀ x ∈ xs, P x

theorem each {xs valid P} (ok : every xs valid = true) (witness : ∀ x, valid x = true → P x) :
    Each xs valid P := by
  rw [every,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_,fun call fn node => executes call fn node ok.1.2 ok.2,
    fun x mem => witness x ((Values.checked_all _ _).mp ok.2 x mem)⟩
  intro p
  rw [Arrays.literal,List.length_map,ite_eq_left ok.1.2]
  rfl

end JsProof.Objects.Intl.Options

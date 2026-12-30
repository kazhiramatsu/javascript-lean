import Test262TemporalConstructorInfinityMap

/-!
The map and spread proof is shared by all scripts of the same arity. It covers the final iterator step after the last value, even at duration width ten.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}

theorem three : Spread false 3 := spread_ok (u := ()) (by kernel_rfl)
theorem four : Spread true 4 := spread_ok (u := ()) (by kernel_rfl)
theorem six : Spread false 6 := spread_ok (u := ()) (by kernel_rfl)
theorem nine : Spread false 9 := spread_ok (u := ()) (by kernel_rfl)
theorem ten : Spread false 10 := spread_ok (u := ()) (by kernel_rfl)

theorem table (ok : shaped f true xs = true) : Spread (cal f) xs.length := by
  rw [shaped,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨⟨fits,used⟩,_⟩ := ok
  have size := of_decide_eq_true (used.resolve_left (by decide))
  rcases size with size|⟨rfl,threeArgs⟩
  · rw [size]
    have enough := (of_decide_eq_true fits).1
    rw [size] at enough
    cases f
    all_goals first | exact three | exact four | exact six | exact nine | exact ten | cases enough
  · rw [threeArgs]; exact three

end JsProof.Test262.TemporalConstructorInfinity

import ObjectArrayLocale

/-!
Representability of the final string is necessary and sufficient once
the ordered picks and the initial measurement are established. The
machine declines an unrepresentable intermediate string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayLocale
open Values
open TypedArrays.Locale (Ops)
open ArrayJoin (Visits Picks render)
variable {S : Type}
variable {ops : Ops S} {h t u : Heap S} {receiver : Value} {sep : Text}
  {args : List Value} {result : Text} {cost id : Nat}

theorem bounded {steps : ArrayJoin.Ops S} {p : ArrayJoin.Plan} {i : Nat} {acc : Text}
    (v : Visits steps p h i acc (.normal result,u) cost)
    (start : acc.length ≤ 9007199254740991) : result.length ≤ 9007199254740991 := by
  generalize eq : (Completion.normal result,u) = out at v
  induction v with
  | done => cases eq;exact start
  | typeError | thrown => cases eq
  | more _ step _ ih =>
    obtain ⟨_,_,_,_,append⟩ := ArrayJoin.advance_iff.mp step
    obtain ⟨size,joined⟩ := ArrayJoin.append_iff.mp append
    refine ih ?_ eq
    rw [joined,List.length_append]
    exact size

theorem Ran.fits (ran : Ran ops h receiver sep args (.normal result,u) cost) :
    result.length ≤ 9007199254740991 := by
  cases ran with
  | ready _ steps => exact bounded steps (Nat.zero_le _)

theorem pieces_iff {parts : List Text}
    (measured : ArrayJoin.measure (ops.adapt args) h id = some (.normal parts.length,t))
    (picks : Picks (ops.adapt args) id t 0 parts u) :
    Ran ops h (.object id) sep args (.normal (render sep 0 [] parts),u) parts.length ↔
      (render sep 0 [] parts).length ≤ 9007199254740991 :=
  ⟨Ran.fits,from_pieces measured picks⟩
end JsProof.Objects.ArrayLocale

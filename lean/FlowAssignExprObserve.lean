import FlowObjectAccept
import ObjectCompoundBinary

/-!
Observation plans run only after their precondition. A read may call a
getter, so retain the returned heap on success, and reject missing,
throwing and non-matching observations independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.AssignExpr
open Objects
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectEffect (Code next lift chain atomic)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {h t : Heap S} {ready : Bool} {test : Objects.Value → Bool}
  {get : Heap S → Option (Outcome S Objects.Value)}

def checkRead (ready : Bool) (get : Heap S → Option (Outcome S Objects.Value))
    (test : Objects.Value → Bool) : Plan (Heap S) Q R Unit :=
  (ObjectEffect.require ready).bind fun _ =>
    ObjectEffect.normal (lift get) fun v => ObjectEffect.require (test v)

theorem check_read_iff : Runs sys (checkRead ready get test) h () t ↔
    (do
      guard ready
      let (.normal v,u) ← get h | none
      guard (test v)
      return u) = some t := by
  rw [checkRead,Runs.bind_iff]
  cases ready with
  | false =>
    constructor
    · rintro ⟨⟨⟩,_,bad,_⟩; cases (ObjectEffect.require_iff.mp bad).1
    · intro bad; cases bad
  | true =>
    cases hit : get h with
    | none =>
      constructor
      · rintro ⟨⟨⟩,_,yes,rest⟩
        cases (ObjectEffect.require_iff.mp yes).2
        obtain ⟨_,_,got,_⟩ := ObjectEffect.normal_iff.mp rest
        have bad := Runs.action_iff.mp got
        rw [hit] at bad
        cases bad
      · intro bad; cases bad
    | some pair =>
      obtain ⟨status,u⟩ := pair
      constructor
      · rintro ⟨⟨⟩,_,yes,rest⟩
        cases (ObjectEffect.require_iff.mp yes).2
        obtain ⟨v,_,got,seen⟩ := ObjectEffect.normal_iff.mp rest
        cases Option.some.inj (hit.symm.trans (Runs.action_iff.mp got))
        obtain ⟨ok,rfl⟩ := ObjectEffect.require_iff.mp seen
        change (do guard (test v); return u) = some u
        rw [ok]; rfl
      · intro ok
        cases status with
        | typeError | throwValue => cases ok
        | normal v =>
          change (do guard (test v); return u) = some t at ok
          cases seen : test v with
          | false => rw [seen] at ok; cases ok
          | true =>
            rw [seen] at ok
            cases ok
            exact ⟨(),_,ObjectEffect.require_iff.mpr ⟨rfl,rfl⟩,ObjectEffect.normal_iff.mpr
              ⟨_,_,Runs.action_iff.mpr hit,ObjectEffect.require_iff.mpr ⟨seen,rfl⟩⟩⟩

end JsProof.Flow.AssignExpr

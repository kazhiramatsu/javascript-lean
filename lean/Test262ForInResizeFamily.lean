import Test262ForInResizeDigits

/-!
Every constructor in the checked harness roster gets a separate order
choice. Both the ordinary-order run and the violating run obey exactly
the same membership and uniqueness obligations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInResize
open JsProof.Objects.TypedArrays (Element View Witness)
open JsProof.Values (Text)
open GeneratorMeta (ascii)
open ForOf.Resize (constructors)


abbrev Schedule := List (List Nat)

inductive Family (p : Program) : List Element → Schedule → Prop
  | empty : Family p [] []
  | cons : Allowed (record p e) ks → Family p es rest → Family p (e::es) (ks::rest)

def ownOrder (p : Program) : List Element → Schedule
  | [] => []
  | e::es => indices (record p e) :: ownOrder p es

theorem ordered {p} (ok : Valid p) (es) : Family p es (ownOrder p es) := by
  induction es with
  | nil => exact .empty
  | cons e es ih =>
    rw [ownOrder,ascending ok]
    exact .cons (primary ok e) ih

theorem next_iff (r : Ending) (n : Nat) :
    r.next = .passed (n+1) ↔ r = .passed n := by
  cases r with
  | passed _ => exact ⟨fun h => congrArg Ending.passed (Nat.succ.inj (Ending.passed.inj h)),
                      fun h => congrArg Ending.next h⟩
  | failed _ _ => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩

theorem success_iff {p es runs} (ok : Valid p) (family : Family p es runs) :
    run p runs = .passed es.length ↔ runs = ownOrder p es := by
  induction family with
  | empty => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @cons e ks es rest legal _ ih =>
    rw [run,ownOrder,ascending ok,List.length_cons]
    dsimp only
    by_cases h : accumulate [] ks = p.expected
    · rw [ite_eq_left h,next_iff,ih,List.cons.injEq]
      exact ⟨fun eq => ⟨(accepted_iff ok ks).mp h,eq⟩,And.right⟩
    · rw [ite_eq_right h]
      exact ⟨fun bad => (nomatch bad),
        fun bad => False.elim (h ((accepted_iff ok ks).mpr (List.cons.inj bad).1))⟩

theorem alternative_failure {p} (ok : Valid p) (e : Element) (es : List Element) :
    Family p (e::es) ([0,2,1] :: ownOrder p es) ∧
      run p ([0,2,1] :: ownOrder p es) = .failed 0 (ascii "021") := by
  have mismatch : accumulate [] [0,2,1] ≠ p.expected :=
    fun h => absurd ((accepted_iff ok _).mp h) (by decide)
  exact ⟨.cons (alternative ok e) (ordered ok es),
    first_failure p mismatch [] (ownOrder p es) (fun _ h => nomatch h)⟩

structure Boundary (p : Program) (float16 : Bool) : Prop where
  length : (constructors float16).length = if float16 then 15 else 14
  success : ∀ runs, Family p (constructors float16) runs →
    (run p runs = .passed (constructors float16).length ↔
      runs = ownOrder p (constructors float16))
  possible : Family p (constructors float16) (ownOrder p (constructors float16))
  countermodel : ∃ runs, Family p (constructors float16) runs ∧
    run p runs = .failed 0 (ascii "021")

theorem boundary {p} (ok : Valid p) (float16 : Bool) : Boundary p float16 :=
  ⟨ForOf.Resize.roster_length float16,fun _ => success_iff ok,ordered ok _,
   ⟨_,alternative_failure ok .uint8 (constructors float16).tail⟩⟩

end JsProof.Test262.ForInResize

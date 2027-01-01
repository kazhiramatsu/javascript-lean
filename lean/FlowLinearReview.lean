import FlowLinearOptional

/-! Compile a list of partial observations before an arbitrary suffix.
A failed observation is a blocked transition. Passing observations
preserve the current state for their suffix. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {S C A : Type} (verify : C → Option Unit)

def review : List C → Code S A → Code S A
  | [], x => x
  | c::cs, x => .read fun _ => fetch (verify c) fun _ => review cs x

theorem review_eq (all : List C → Option Unit)
    (nil : all [] = some ()) (cons : ∀ c cs, all (c::cs) = (verify c >>= fun _ => all cs))
    (cs : List C) (x : Code S A) (s : S) :
    effect (review verify cs x) s = (all cs >>= fun _ => effect x s) := by
  induction cs with
  | nil => rw [review,nil]; rfl
  | cons c cs ih =>
    rw [review,effect,lookup,cons]
    cases verify c with
    | none => rfl
    | some => exact ih

theorem store_review (all : List C → Option Unit)
    (nil : all [] = some ()) (cons : ∀ c cs, all (c::cs) = (verify c >>= fun _ => all cs))
    (cs : List C) (x : Code S Unit) (s : S) :
    store (review verify cs x) s = (all cs >>= fun _ => store x s) := by
  rw [store,review_eq verify all nil cons]
  cases all cs <;> rfl

theorem review_append (xs ys : List C) (x : Code S A) (s : S) :
    effect (review verify (xs ++ ys) x) s =
      effect (review verify xs (review verify ys x)) s := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,review,review,effect,effect,lookup,lookup]
    cases verify c with
    | none => rfl
    | some => exact ih

end JsProof.Flow.Linear

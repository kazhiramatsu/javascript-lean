import FlowEffect
import ObjectCompound

/-!
Sequence ordinary-object operations on Flow's stack machine. TypeError and
a thrown value both stop the current continuation with precisely the heap
returned by the failing operation. Missing operations have no such exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectEffect
open Effect (Step Implements)
open Objects (Outcome)

abbrev Code (S Q R A : Type) := Plan (Objects.Heap S) Q R (Objects.Completion A)
abbrev Operation (S A : Type) := Step (Objects.Heap S) (Objects.Completion A)

variable {S Q R A B : Type} {sys : System (Objects.Heap S) Q R}

def lift (f : Operation S A) : Code S Q R A :=
  .action f "unsupported object operation"

def continueWith (k : A → Code S Q R B) : Objects.Completion A → Code S Q R B
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)
  | .normal a => k a

def next (first : Code S Q R A) (k : A → Code S Q R B) : Code S Q R B :=
  first.bind (continueWith k)

theorem atomic (f : Operation S A) : Implements sys (lift f) f :=
  Implements.action _ _

theorem chain {first : Code S Q R A} {k : A → Code S Q R B}
    {f : Operation S A} {g : A → Operation S B}
    (a : Implements sys first f) (b : ∀ x, Implements sys (k x) (g x)) :
    Implements sys (next first k) (fun h => Objects.Compound.chain (f h) g) := by
  let tail : Objects.Completion A → Operation S B := fun
    | .normal x => g x
    | .typeError => fun t => some (.typeError,t)
    | .throwValue e => fun t => some (.throwValue e,t)
  have exactTail : ∀ c, Implements sys (continueWith k c) (tail c) := by
    intro c
    cases c with
    | normal x => exact b x
    | typeError => exact Implements.done (.typeError : Objects.Completion B)
    | throwValue e => exact Implements.done (.throwValue e : Objects.Completion B)
  intro s out t
  dsimp only
  rw [next,a.bind exactTail,Effect.sequence,Objects.Compound.chain]
  cases f s with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem map {first : Code S Q R A} {f : Operation S A}
    (a : Implements sys first f) (g : Outcome S A → Outcome S B) :
    Implements sys (first.bind fun result => .read fun h =>
        .write (g (result,h)).2 (.done (g (result,h)).1))
      (fun h => (f h).map g) := by
  let tail := fun v (h : Objects.Heap S) => some (g (v,h))
  have second : ∀ v, Implements sys (.read fun h =>
      .write (g (v,h)).2 (.done (g (v,h)).1)) (tail v) := by
    intro v s out t
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
  intro s out t
  dsimp only
  rw [a.bind second,Effect.sequence]
  cases f s <;> rfl

end JsProof.Flow.ObjectEffect

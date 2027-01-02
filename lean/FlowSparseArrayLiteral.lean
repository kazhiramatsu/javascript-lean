import FlowAnnexEvalCells
import Test262ForOfArrayRealm

/-!
A linear plan for sparse array literals. Holes advance the index without
allocating a descriptor. The length guard precedes construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SparseArray
open Flow.Linear Objects
open AnnexEvalComposition (Trace)
variable {W : Type} {w z : W}


def cells (index : Nat) : Arrays.Slots → Code W (List (Key × Descriptor))
  | [] => .done []
  | none::xs => .read fun _ => cells (index+1) xs
  | some v::xs =>
    let field := (Assign.indexKey index,Descriptor.fresh v)
    (cells (index+1) xs).bind fun tail => .done (field::tail)

theorem cells_eq (index : Nat) (xs : Arrays.Slots) (w : W) :
    effect (cells index xs) w = some (Arrays.cells index xs,w) := by
  induction xs generalizing index with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih (index+1)
    | some v => rw [cells,sequence,ih]; rfl

def literal (proto : Option ObjectId) (xs : Arrays.Slots) : Code W Object :=
  if xs.length ≤ Arrays.maxLength then
    (cells 0 xs).bind fun ds =>
      .done {prototype := proto,properties := (Assign.lengthKey,Arrays.lengthDesc xs.length true)::ds}
  else .blocked "invalid literal length"

theorem literal_eq (proto : Option ObjectId) (xs : Arrays.Slots) (w : W) :
    effect (literal proto xs) w = (Arrays.literal proto xs).map fun o => (o,w) := by
  rw [literal,Arrays.literal]
  by_cases bound : xs.length ≤ Arrays.maxLength
  · rw [ite_eq_left bound,ite_eq_left bound,sequence,cells_eq];rfl
  · rw [ite_eq_right bound,ite_eq_right bound];rfl

theorem literal_iff {xs : Arrays.Slots} {proto : Option ObjectId} {o : Object} :
    Trace (literal proto xs) w o z ↔ Arrays.literal proto xs = some o ∧ w = z := by
  rw [Trace,trace_iff,literal_eq]
  cases Arrays.literal proto xs with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some a =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

end JsProof.Test262.SparseArray

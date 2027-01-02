import FlowArrayFromMutateGetter

/-! A successful next reads val before isDone, then allocates one result.
The failing method signals an abrupt completion without these reads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}


def get (n base i : Nat) (k : Key) : Code Memory (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get (fire n base) i k (.object i) h.nodes.length

theorem get_eq (n base i : Nat) (k : Key) (h : Memory) :
    effect (get n base i k) h = Objects.get (readHook n base) h i k (.object i) h.nodes.length :=
  Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff (dispatches n base) i k (.object i) h.nodes.length) h

def next (n base i : Nat) : Code Memory V :=
  (get n base i valKey).bind fun
  | .normal x => (get n base i finished).bind fun
    | .normal (.primitive (.flag b)) => .read fun u =>
      let (id,z) := Objects.IteratorResult.create u IteratorCells.Id.root x b
      .write z (.done (.object id))
    | _ => .blocked "unsupported completion flag"
  | _ => .blocked "unsupported value getter"

theorem next_eq (n base i : Nat) (h : Memory) :
    effect (next n base i) h = nextCounter n base h i := by
  rw [next,sequence,get_eq,nextCounter]
  apply Flow.Linear.continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal x =>
    dsimp only
    rw [sequence,get_eq]
    apply Flow.Linear.continue_eq
    rintro ⟨done,v⟩
    cases done with
    | normal value =>
      cases value with
      | primitive d => cases d <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem next_iff {base : Nat} {result : V} :
    Runs machine (next n base i) h result t ↔
      callCounter n base false advanceFn (.object i) [] h = (.normal result,t) := by
  rw [Flow.Linear.runs_iff,next_eq,callCounter]
  rw [ite_eq_right (fun q => (by decide : advanceFn ≠ openFn) q.1),ite_eq_left ⟨rfl,rfl⟩]
  cases nextCounter n base h i with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some pair =>
    obtain ⟨value,last⟩ := pair
    rw [Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
    exact and_congr ⟨fun z => by cases z; rfl,fun z => by cases z; rfl⟩ Iff.rfl

theorem ordered {base : Nat} {result : V} (run : Runs machine (next n base i) h result t) :
    ∃ x u b v j,
      Objects.Get (readHook n base) h i valKey (.object i) h.nodes.length (.normal x,u) ∧
      Objects.Get (readHook n base) u i finished (.object i) u.nodes.length (.normal (flag b),v) ∧
      Objects.IteratorResult.Created v IteratorCells.Id.root x b j t ∧ result = .object j :=
  IteratorMutate.ordered (by rw [← next_eq]; exact Flow.Linear.runs_iff.mp run)

end JsProof.Test262.IteratorMutateComposition

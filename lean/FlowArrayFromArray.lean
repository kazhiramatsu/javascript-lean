import FlowArrayFromOrdinary

/-! For a fresh array, allocation fixes the prototype, and every slot
write checks the current length descriptor and absence of the index.
The last frame validates the final length before installing it. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FromPlan
open Linear (Code effect machine sequence)
open Objects (Heap ObjectId)
open Objects.Iteration
open Objects.Iteration.ArrayFrom (Context Ops Operation Action Frame End Phase)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {ctx : Context}
  {p q : Frame} {out : End S} {fuel : Nat}
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.Assignment.Closing (Hooks)
open Linear (insist fetch)
open Test262.TypedIntrinsic (dispatch dispatches)

def arrayTarget (proto : ObjectId) (size : Option Nat) : Code (Heap S) (Objects.Completion ObjectId) :=
  insist (decide (size.getD 0 ≤ Arrays.maxLength)) <| .read fun h =>
    let (id,t) := h.allocate (Arrays.build (some proto) (size.getD 0) [])
    .write t (.done (.normal id))

theorem array_target (proto : ObjectId) (size : Option Nat) (h : Heap S) :
    effect (arrayTarget proto size) h = ArrayFrom.arrayTarget proto h size := by
  rw [arrayTarget,Linear.test,ArrayFrom.arrayTarget]
  rfl

def arrayDefine (id k : Nat) (x : Objects.Value) : Code (Heap S) (Objects.Completion Unit) :=
  .read fun h => fetch (h.node id) fun o => fetch (Arrays.lengthOf o) fun
    | (len,true) =>
      insist (o.extensible && (o.own (indexKey k)).isNone && decide (k < Arrays.maxLength)) <|
        fetch (Arrays.defineSlot o len true (indexKey k) (.fresh x)) fun updated =>
          .write (h.setNode id updated) (.done (.normal ()))
    | (_,false) => .blocked "non-writable array length"

theorem array_define (id k : Nat) (x : Objects.Value) (h : Heap S) :
    effect (arrayDefine id k x) h = ArrayFrom.arrayDefine h id k x := by
  rw [arrayDefine,effect,ArrayFrom.arrayDefine]
  apply Linear.lookup_eq
  intro o
  apply Linear.lookup_eq
  rintro ⟨len,_|_⟩
  · rfl
  · rw [Linear.test]
    apply Linear.continue_eq
    intro
    exact Linear.lookup_eq (fun _ => rfl)

def arrayLength (id n : Nat) : Code (Heap S) (Objects.Completion Unit) :=
  .read fun h => fetch (h.node id) fun obj =>
    insist (Collect.available obj n)
      (.write (h.setNode id (Arrays.withLength obj n true)) (.done (.normal ())))

theorem array_length (id n : Nat) (h : Heap S) :
    effect (arrayLength id n) h = ArrayFrom.arrayLength h id n := by
  rw [arrayLength,effect,ArrayFrom.arrayLength,Collect.finish]
  cases h.node id with
  | none => rfl
  | some o =>
    change effect (insist (Collect.available o n) _) h = _
    rw [Linear.test]
    dsimp only [Bind.bind,Option.bind]
    cases (guard (Collect.available o n) : Option Unit) <;> rfl

theorem created {proto : ObjectId} {size : Option Nat} {status : Objects.Completion ObjectId}
    (ok : Runs machine (arrayTarget proto size) h status t) :
    let a := Arrays.build (some proto) (size.getD 0) []
    Arrays.Constructs (some proto) (ArrayFrom.args size) (some a) ∧
      (status,t) = (.normal (h.allocate a).1,(h.allocate a).2) := by
  rw [Linear.runs_iff,array_target] at ok
  exact ArrayFrom.array_built ok

end JsProof.Flow.FromPlan

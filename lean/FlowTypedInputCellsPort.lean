import FlowTypedSequenceConstruct
import FlowTypedPrimitive
import FlowTypedStorageCommit
import Test262TypedInputCells

/-! Both ordinary sources and iterator-derived inputs use the same
element conversion port. It checks the destination and the next write
index before invoking user hooks and commits only normal scalar results. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCellsComposition
open TypedInputCells
open TypedStaticGate.Id (src)
open TypedInput (request)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
open ByteConversions (Column)
variable {p : TypedInputCells.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {i : Nat} {big : Bool} {cb : Objects.Calls TypedInputCells.State}
open Objects.Assign (lengthKey)
open Objects.ArraySearch (truncate toLength)
open Flow.Linear (continue_eq lookup_eq)
open TypedPrimitiveComposition (after after_effect)

def size (cb : Objects.Calls TypedInputCells.State) (i : Nat) :
    Code Memory (Objects.Completion Nat) :=
  (Flow.TypedSequence.get ⟨cb,callable⟩ i lengthKey).bind fun
    | .typeError => .done .typeError
    | .throwValue x => .done (.throwValue x)
    | .normal (.primitive (.number n)) => .done (.normal (toLength (truncate n)))
    | _ => .blocked "expected a numeric length"

theorem size_effect (cb : Objects.Calls TypedInputCells.State) (i : Nat) (h : Memory) :
    effect (size cb i) h = length cb h i := by
  rw [size,sequence,Flow.TypedSequence.get_effect,length]
  apply continue_eq
  rintro ⟨res,u⟩
  cases res with
  | normal v =>
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def write (big : Bool) : V → Code Memory (Objects.Completion Unit)
  | .object _ => .blocked "object did not produce a primitive"
  | .symbol _ => .done .typeError
  | .primitive d => fetch (TypedArrayWrite.scalar big d) fun
    | .normal _ => .read fun h =>
      .write {h with extra := {h.extra with raw := h.extra.raw ++ [d]}} (.done (.normal ()))
    | .typeError => .done .typeError
    | .throwValue err => .done (.throwValue err)

theorem write_effect (big : Bool) (v : V) (h : Memory) :
    effect (write big v) h = append big v h := by
  cases v with
  | primitive d =>
    rw [write]
    apply lookup_eq
    intro x
    cases x <;> rfl
  | _ => rfl

def put (big : Bool) (cb : Objects.Calls TypedInputCells.State) (i k : Nat) (v : V) :
    Code Memory (Objects.Completion Unit) :=
  .read fun h => fetch h.extra.place fun a =>
    require (a.target = i ∧ k = h.extra.raw.length ∧ k < a.count) <|
      after (Flow.Coercion.run (Flow.Coercion.methods (conversion cb))
        Symbols.Constant.toPrimitive.id (some .number) v) (write big)

theorem put_effect (big : Bool) (cb : Objects.Calls TypedInputCells.State)
    (i k : Nat) (v : V) (h : Memory) :
    effect (put big cb i k v) h = TypedInputCells.put big cb h i k v := by
  rw [put,effect,TypedInputCells.put]
  apply lookup_eq
  intro a
  rw [Flow.Linear.require_eq]
  apply continue_eq
  intro _
  exact after_effect (Flow.Linear.effect_of_implements
    (Flow.Coercion.run_iff (Flow.Coercion.models machine (conversion cb)) _ _ v) h)
      (write_effect big)

def port (big : Bool) (cb : Objects.Calls TypedInputCells.State) :
    Flow.TypedSequence.Port TypedInputCells.State where
  length := size cb
  put := put big cb
  construct := fun _ _ => .blocked "instance construction path"

theorem models (big : Bool) (cb : Objects.Calls TypedInputCells.State) :
    Flow.TypedSequence.Models (port big cb) (shared (ops big cb)) :=
  ⟨size_effect cb,fun _ _ _ => rfl,put_effect big cb⟩

end JsProof.Test262.TypedInputCellsComposition

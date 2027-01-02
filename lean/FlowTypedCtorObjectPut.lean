import FlowTypedSequenceConstruct
import FlowClassToPrimitiveExotic
import FlowLinearOptional
import Test262TypedCtorObject

/-! The array-like length port retains its getter effect. Indexed
writes check their allocated target and position before invoking numeric
conversion. A conversion hook can mutate the original input array. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObjectComposition
open TypedCtorObject
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticGate.Id (typed)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect fetch sequence isolate isolate_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {p : TypedCtorObject.Program} {s : Source} {e : Element}
  {z : End TypedCtorObject.State} {a : Place} {h t : Memory} {i target : Nat} {v : V}
open Flow.Linear (lookup_eq continue_eq)
open Objects.ArraySearch (toLength truncate)
open Objects.Assign (lengthKey)

def size (s : Source) (i : Nat) : Code Memory (Objects.Completion Nat) :=
  (Flow.TypedSequence.get ⟨call s,callable⟩ i lengthKey).bind fun
    | .normal (.primitive (.number n)) =>
      let count := toLength (truncate n)
      .read fun t => .write (emit t (.length count)) (.done (.normal count))
    | _ => .blocked "expected numeric source length"

theorem size_effect (s : Source) (i : Nat) (h : Memory) :
    effect (size s i) h = TypedCtorObject.size s h i := by
  rw [size,sequence,Flow.TypedSequence.get_effect,TypedCtorObject.size]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal value =>
    cases value with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def convert (s : Source) (v : V) : Code Memory (Objects.Completion V) :=
  Flow.Coercion.run (Flow.Coercion.methods (methods s)) Symbols.Constant.toPrimitive.id
    (some .number) v

theorem convert_effect (s : Source) (v : V) (h : Memory) :
    effect (convert s v) h = Objects.Conversion.Exotic.run (methods s)
      Symbols.Constant.toPrimitive.id h (some .number) v :=
  Flow.Linear.effect_of_implements
    (Flow.Coercion.run_iff (Flow.Coercion.models machine (methods s)) _ _ v) h

def put (s : Source) (target i : Nat) (v : V) : Code Memory (Objects.Completion Unit) :=
  .read fun h =>
    fetch h.extra.place fun a =>
    Flow.Linear.insist (decide (target = a.target ∧ i = h.extra.raw.length ∧ i < a.count)) <|
      (convert s v).bind fun
      | .normal (.primitive d) =>
        fetch (TypedArrayWrite.scalar s.big d) fun
          | .normal _ => .read fun g => .write (storeValue g i v d) (.done (.normal ()))
          | _ => .blocked "expected a writable scalar"
      | _ => .blocked "expected a primitive result"

theorem put_effect (s : Source) (target i : Nat) (v : V) (h : Memory) :
    effect (put s target i v) h = TypedCtorObject.put s h target i v := by
  rw [put,effect,TypedCtorObject.put]
  apply lookup_eq
  intro a
  rw [Flow.Linear.test]
  apply continue_eq
  intro _
  rw [sequence,convert_effect]
  apply continue_eq
  rintro ⟨res,g⟩
  cases res with
  | normal value =>
    cases value with
    | primitive d =>
      apply lookup_eq
      intro scalar
      cases scalar <;> rfl
    | _ => rfl
  | _ => rfl

theorem positioned {status : Objects.Completion Unit}
    (ran : Runs machine (put s target i v) h status t) : Positioned s h target i v status t := by
  rw [Flow.Linear.runs_iff,put_effect] at ran
  exact TypedCtorObject.positioned ran

def port (s : Source) : Flow.TypedSequence.Port TypedCtorObject.State where
  length := size s
  put := put s
  construct := fun _ _ => .blocked "constructor already allocated the receiver"

theorem models (s : Source) : Flow.TypedSequence.Models (port s) (shared (ops s)) :=
  ⟨size_effect s,fun _ _ _ => rfl,put_effect s⟩

def Constructed (s : Source) (e : Element) (z : End TypedCtorObject.State) :=
  Flow.TypedSequence.Constructed (port s) (ops s) e request (initial s) z

theorem constructed_iff : Constructed s e z ↔
    Objects.TypedArrays.ObjectInput.Constructs (ops s) e request (initial s) z :=
  Flow.TypedSequence.construct_iff (models s)

end JsProof.Test262.TypedCtorObjectComposition

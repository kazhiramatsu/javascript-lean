import FlowTypedSetStorePort
import FlowTypedInputBigPort
import FlowClassBoxing
import Test262TypedSetPrimitiveCast

/-! ToObject remembers the primitive in the fresh wrapper. Convert a
source item before consulting the live view. Failed integer parsing
allocates an exception object and does not append a write. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitiveComposition
open TypedSetPrimitive
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open Flow.Linear (Code effect sequence fetch require)
open GeneratorMeta (V)
open Values (Datum)
variable {h t : Memory} {e : Element} {f : Factory} {k : Family} {n : Nat}
  {v : V} {normalize : Datum → Option Datum}
open TypedArrayStates (targetId)
open TypedSetGate (isBig)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayBigConversionComposition (primitive)
open TypedInputBigComposition (primitive_effect)

def realm : Objects.Boxing.Realm State := ⟨0,prototype,remember⟩

def box (v : V) : Code Memory (Objects.Completion Nat) :=
  match v with
  | .primitive .null | .primitive .undef => .done .typeError
  | .object i => .done (.normal i)
  | _ => Flow.ObjectWrapper.wrap realm v

theorem box_effect (v : V) (h : Memory) : effect (box v) h = toObject h v := by
  have wrapped := Flow.ObjectWrapper.wrap_effect realm
  cases v with
  | primitive d =>
    cases d with
    | undef | null => rfl
    | _ => exact wrapped _ h
  | object => rfl
  | symbol => exact wrapped _ h

def store (normalize : Datum → Option Datum) (i : Nat) (x : Datum) :
    Code Memory (Objects.Completion Unit) :=
  .read fun h =>
    if h.extra.detached then .done (.normal ())
    else fetch (normalize x) fun y => .write (TypedSetStore.recordEdit h ⟨i,x,y⟩)
      (.done (.normal ()))

theorem store_effect (normalize : Datum → Option Datum) (i : Nat) (x : Datum) (h : Memory) :
    effect (store normalize i x) h = write normalize h i x := by
  rw [store,effect,write]
  cases h.extra.detached <;> cases normalize x <;> rfl

def failSyntax : Code Memory (Objects.Completion Unit) :=
  (Flow.Linear.emit (fun h => h.allocate {prototype:=some 6})).bind fun id =>
    .read fun t => .write {t with extra:={t.extra with
      data:={t.extra.data with syntaxError:=some id}}} (.done (.throwValue (.object id)))

theorem fail_effect (h : Memory) : effect failSyntax h = some (syntaxFailure h) := rfl

def assign (normalize : Datum → Option Datum) (big : Bool) (dst i : Nat) (v : V) :
    Code Memory (Objects.Completion Unit) :=
  require (dst = targetId) <|
    if big then
      (primitive v).bind fun
        | .value z => store normalize i (.big z)
        | .syntaxError => failSyntax
        | .typeError => .done .typeError
        | _ => .blocked "unsupported integer source"
    else
      match v with
      | .symbol _ => .done .typeError
      | .object _ => .blocked "unexpected object"
      | .primitive x => fetch (TypedArrayWrite.scalar false x) fun
        | .normal y => store normalize i y
        | .typeError => .done .typeError
        | .throwValue _ => .blocked "unexpected scalar conversion"

theorem assign_effect (normalize : Datum → Option Datum) (big : Bool) (dst i : Nat) (v : V)
    (h : Memory) : effect (assign normalize big dst i v) h = put normalize big h dst i v := by
  unfold assign put
  rw [Flow.Linear.require_eq]
  apply Flow.Linear.continue_eq
  intro _
  cases big with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true)]
    cases v with
    | symbol | object => rfl
    | primitive x =>
      apply Flow.Linear.lookup_eq
      intro status
      cases status with
      | normal y => exact store_effect normalize i y h
      | _ => rfl
  | true =>
    rw [ite_eq_left (rfl : true = true),ite_eq_left (rfl : true = true)]
    rw [sequence,primitive_effect]
    cases BigIntConversion.toBigInt v with
    | none => rfl
    | some status =>
      cases status with
      | value z => exact store_effect normalize i (.big z) h
      | _ => rfl

def port (normalize : Datum → Option Datum) (k : Family) :
    Flow.TypedTransfer.Port State :=
  { TypedSetStoreComposition.port (dispatch hooks.call) hooks k with
    box := box
    put := assign normalize (isBig k) }

theorem models (normalize : Datum → Option Datum) (k : Family) (n : Nat) :
    Flow.TypedTransfer.Models (port normalize k) (machine normalize k n) :=
  let base := TypedSetStoreComposition.models (a := hooks) (dispatches _) k n
  ⟨base.fire,base.number,box_effect,assign_effect normalize (isBig k),base.copy⟩

end JsProof.Test262.TypedSetPrimitiveComposition

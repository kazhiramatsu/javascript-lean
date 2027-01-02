import FlowTypedFillCoerceCast
import FlowTypedSetStorePort
import FlowTypedSetStorePrefix
import Test262TypedSetCoerce

/-! Dispatch ordinary and array valueOf and toString methods in the
source realm. Record the function and receiver at every successful call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerceComposition
open TypedSetCoerce
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open Values (Datum)
open DataViewFlow (Trace)
variable {h t : Mem} {f : Factory} {e : Element} {z : End (State TypedSetCoerce.Trace)}
  {p : TypedSetCoerce.Program}
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open TypedFillCoerceComposition (convert convert_effect)
open TypedPrimitiveComposition (after after_effect)
open TypedTransferPlans (raw raw_effect)
open TypedArrayStates (targetId)

def fire (p : TypedSetCoerce.Program) : Dispatcher (State TypedSetCoerce.Trace) Empty Empty :=
  fun fn self args =>
    match self,args with
    | .object i,[] => .read fun h =>
      match p.answer h i fn with
      | some v => .write {h with extra:={h.extra with data:=(fn,i)::h.extra.data}} (.done (.normal v))
      | none => .done .typeError
    | _,_ => .done .typeError

theorem fire_effect (p : TypedSetCoerce.Program) (fn : Nat) (self : V) (args : List V) (h : Mem) :
    effect (fire p fn self args) h = some (p.hooks.call fn self args h) := by
  cases self with
  | primitive | symbol => rfl
  | object i =>
    cases args with
    | cons => rfl
    | nil =>
      rw [fire,effect,Program.hooks]
      dsimp only
      cases p.answer h i fn <;> rfl

theorem dispatches (p : TypedSetCoerce.Program) :
    Dispatches Flow.Linear.machine (fire p) p.hooks.call := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff,fire_effect,Option.some.injEq]

def cast (p : TypedSetCoerce.Program) (i : Nat) (d : Datum) :
    Code Mem (Objects.Completion Unit) :=
  (convert p.kind d).bind fun
  | .normal value => TypedSetStoreComposition.store i value
  | _ => .blocked "expected normal conversion"

theorem cast_effect (p : TypedSetCoerce.Program) (i : Nat) (d : Datum) (h : Mem) :
    effect (cast p i d) h = p.write i d h := by
  rw [cast,sequence,convert_effect,Program.write]
  cases TypedFillCoerce.cast p.kind d with
  | none => rfl
  | some status =>
    cases status with
    | normal y => exact TypedSetStoreComposition.store_effect i y h
    | _ => rfl

def put (p : TypedSetCoerce.Program) (id i : Nat) (x : V) :
    Code Mem (Objects.Completion Unit) :=
  require (id = targetId) <| after (raw (fire p) p.hooks.callable x) (cast p i)

theorem put_effect (p : TypedSetCoerce.Program) (id i : Nat) (x : V) (h : Mem) :
    effect (put p id i x) h = p.put h id i x := by
  rw [put,Flow.Linear.require_eq,Program.put]
  apply Flow.Linear.continue_eq
  intro _
  exact after_effect (raw_effect (dispatches p) p.hooks.callable x h) (cast_effect p i)

def port (p : TypedSetCoerce.Program) : Flow.TypedTransfer.Port (State TypedSetCoerce.Trace) :=
  { TypedSetStoreComposition.port (fire p) p.hooks p.kind with put := put p }

theorem models (p : TypedSetCoerce.Program) : Models (port p) p.machine :=
  let base := TypedSetStoreComposition.models (a := p.hooks) (dispatches p) p.kind p.values.length
  ⟨base.fire,base.number,base.box,put_effect p,base.copy⟩

end JsProof.Test262.TypedSetCoerceComposition

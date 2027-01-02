import JModelArraySetterInvoke
import FlowClassCallbackHookProgram

/-! Use the same algorithm for ordinary and setter-aware calls. Replace
only the traversal read port. Closure effects, allocation, offset
conversion and callback invocation are preserved on the same heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open Flow.Callback.Replacement (Methods Models)
open Test262.SearchEffects.HookFlow (number number_effect)
open Test262.SearchEffects (project merge)

def offset (x : V) : ResultCode ArraySearch.Offset :=
  match x with
  | .primitive (.text s) =>
    if s.all CallbackScripts.allowed then number x else .done (.normal (.natural 0))
  | _ => number x

theorem offset_effect (x h) : effect (offset x) h = CallbackScripts.offset h x := by
  unfold offset CallbackScripts.offset
  cases x with
  | primitive d =>
    cases d with
    | text s =>
      dsimp only
      cases s.all CallbackScripts.allowed
      · rfl
      · exact number_effect (.primitive (.text s)) h
    | _ => dsimp only; rw [number_effect]
  | _ => dsimp only; rw [number_effect]

def allocate (_ : ObjectId) (len : Nat) : ResultCode ObjectId :=
  if len ≤ Arrays.maxLength then
    .read fun h =>
      let next := ArrayScripts.allocate (project h) (Arrays.build (some ArrayScripts.arrayProto) len [])
      .write (merge h next.2) (.done (.normal h.nodes.length))
  else SearchEffects.HookFlow.raise .rangeError

theorem allocate_effect (i n h) : effect (allocate i n) h = CallbackScripts.allocate h i n := by
  rw [allocate,CallbackScripts.allocate]
  by_cases safe : n ≤ Arrays.maxLength
  · rw [ite_eq_left safe,ite_eq_left safe]; rfl
  · rw [ite_eq_right safe,ite_eq_right safe]; rfl

def define (id : ObjectId) (index : Nat) (x : V) : ResultCode Unit :=
  .read fun h =>
  insist (ArrayScripts.isArray (project h) id) <|
    fetch (h.node id) fun o =>
      let k := Assign.indexKey index
      insist (o.extensible && (o.own k).isNone) <|
        fetch (SearchEffects.updated o k (.fresh x) true) fun after =>
          .write (h.setNode id after) (.done (.normal ()))

theorem define_effect (i n v h) : effect (define i n v) h = CallbackScripts.create h i n v := by
  rw [define,effect,CallbackScripts.create]
  apply Flow.Linear.Gate.allowed
  intro _
  apply Reads.visit
  intro o
  apply Flow.Linear.Gate.allowed
  intro _
  apply Reads.visit
  intro obj
  rfl

def ordinary (fs : Table) : Methods SetterScripts.State where
  base := { SearchEffects.HookFlow.methods with convert := offset }
  invoke := invoke fs
  allocate := allocate
  create := define

theorem ordinary_ok (fs) : Models (ordinary fs) (CallbackScripts.ops fs) := by
  refine ⟨⟨SearchEffects.HookFlow.models.box,SearchEffects.HookFlow.models.get,
    SearchEffects.HookFlow.models.has,?_⟩,?_,?_,?_⟩
  · intro x h out t
    rw [runs_iff,ordinary,offset_effect]
    rfl
  · intro c h out t
    rw [runs_iff,ordinary,invoke_effect]
    rfl
  · intro i n h out t
    rw [runs_iff,ordinary,allocate_effect]
    rfl
  · intro i n v h out t
    rw [runs_iff,ordinary,define_effect]
    rfl

def methods (entries : Registry) (fs : Table) : Methods SetterScripts.State :=
  { ordinary fs with base := { (ordinary fs).base with get := load entries } }

theorem models (entries fs) : Models (methods entries fs) (SetterScripts.ops entries fs) := by
  have ok := ordinary_ok fs
  refine ⟨⟨ok.base.box,?_,ok.base.has,ok.base.convert⟩,ok.invoke,ok.allocate,ok.create⟩
  intro i k h out t
  rw [runs_iff,methods,load_effect]
  rfl

end JsProof.JSCert.Registered.ArraySetterVM

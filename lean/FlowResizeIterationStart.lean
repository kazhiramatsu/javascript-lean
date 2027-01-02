import FlowResizeIterationTrace
import FlowTypedViewValidation
import FlowTypedArrayMember
import FlowTypedArrayFactoryBuild
import Test262TypedRABIteratorStart

/-! The borrowed Array method uses ordinary lookup, call and ToObject.
The typed method checks the view before installing the cursor. Both
entry routes yield a cursor with an inherited next method. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeIteration
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
variable {e : Element} {le : Bool} {p : IteratorResize.Plan}
  {s t : IteratorResize.State} {b c : Block} {w u : Level} {out : Answer}
  {x : Row} {z : Final} {exit : IteratorResize.Exit} {fuel : Nat}
open TypedRABIterator (table functionId slots create Started)
open IteratorIndexed (arrayProto loan invoke install inherited)
open StringScripts (getter)
open TypedIntrinsic (Read trace_iff)
open Flow.TypedValidation (enter enter_iff)
variable {k : IteratorResize.Kind} {r : Region}

def loanCall (k : IteratorResize.Kind) : Code Unit IteratorIndexed.State :=
  require (loan heap (method k) = true) <| .read fun _ =>
    match Objects.Lineage.coerce StringCreation.boxes heap (.object owner) with
    | some (.normal id,h) => .done (install h id (method k).kind)
    | _ => .blocked "unavailable borrowed receiver"

theorem loan_iff : DataViewFlow.Trace (loanCall k) () (iterator k) () ↔
    invoke heap true owner (method k) = some (iterator k) := by
  rw [loanCall,TypedArrayFactoryComposition.required]
  constructor
  · rintro ⟨valid,run⟩
    have act := Runs.read_iff.mp (Flow.VM.execution_iff.mp run)
    change Runs _ (.done (install heap owner (method k).kind)) () (iterator k) () at act
    have done := Runs.done_iff.mp act
    rw [invoke]
    change (do guard (loan heap (method k) = true); pure (install heap owner (method k).kind) : Option IteratorIndexed.State) = _
    rw [valid]
    exact congrArg some done.1
  · intro ok
    obtain ⟨valid,_,eq,_⟩ := IteratorIndexed.invoked ok
    exact ⟨valid,Flow.VM.execution_iff.mpr (.read (Runs.done_iff.mpr ⟨eq.symm,rfl⟩))⟩

def Borrow (k : IteratorResize.Kind) :=
  let m := method k
  Read getter heap arrayProto m.property heap.nodes.length (.normal (.object m.id)) heap ∧
  Read getter heap m.id (GeneratorMeta.key "call") heap.nodes.length
    (.normal (.object StringIteration.call.id)) heap ∧
  DataViewFlow.Trace (loanCall k) () (iterator k) ()

theorem borrow_iff : Borrow k ↔ invoke heap true owner (method k) = some (iterator k) := by
  rw [Borrow]
  dsimp only
  rw [trace_iff,trace_iff,loan_iff]
  refine ⟨fun ok => ok.2.2,fun ok => ?_⟩
  have lookups := IteratorIndexed.loaned (h:=heap) (m:=method k)
    (IteratorIndexed.invoked ok).1
  exact ⟨lookups.1,lookups.2,ok⟩

def typedCall (r : Region) (e : Element) (b : Block) (k : IteratorResize.Kind) :
    Code Unit (Objects.Completion IteratorIndexed.State) :=
  (enter (slots r e) (fun _ => .live b.size) (.object owner)).bind fun
    | .normal _ => .done (.normal (install heap owner k))
    | _ => .done .typeError

theorem typed_iff {ans : Objects.Completion IteratorIndexed.State} :
    DataViewFlow.Trace (typedCall r e b k) () ans () ↔ create r e b k = ans := by
  rw [DataViewFlow.Trace,Flow.Linear.trace_iff,typedCall,Flow.Linear.sequence,
    Flow.TypedValidation.effect_eq,create]
  cases Objects.TypedArrays.validate (slots r e) (fun _ => .live b.size) (.object owner) <;>
    dsimp only [Option.bind,Bind.bind,Flow.Linear.effect] <;>
    rw [Option.some.injEq,Prod.mk.injEq] <;> exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

def Begins (r : Region) (e : Element) (b : Block) (k : IteratorResize.Kind) :=
  let it := iterator k
  (∀ derived, Read getter (table derived) 0 (method k).property 4
    (.normal (.object (functionId k))) (table derived)) ∧
  DataViewFlow.Trace (enter (slots r e) (fun _ => .live b.size) (.object owner))
    () (.normal (r.record e b)) () ∧
  DataViewFlow.Trace (typedCall r e b k) () (.normal it) () ∧
  heap.node it.id = none ∧
  it.active.heap.node it.id = some (StringScripts.proto IteratorIndexed.base.owner) ∧
  it.active.cursor.source = some owner ∧ it.active.cursor.index = 0 ∧
  inherited it.active it.id = true ∧
  Read getter it.active.heap it.id IteratorObjects.nextKey it.active.heap.nodes.length
    (.normal (.object IteratorIndexed.base.nextId)) it.active.heap

theorem begins_iff : Begins r e b k ↔ Started r e b k := by
  constructor
  · rintro ⟨look,valid,issue,fresh,proto,src,idx,next,_⟩
    exact ⟨fun d => trace_iff.mp (look d),enter_iff.mp valid,typed_iff.mp issue,
      fresh,proto,src,idx,next⟩
  · intro ok
    exact ⟨fun d => trace_iff.mpr (ok.methodRead d),enter_iff.mpr ok.validation,
      typed_iff.mpr ok.issued,ok.fresh,ok.prototype,ok.source,ok.index,ok.nextMethod,
      trace_iff.mpr (IteratorIndexed.method_found ok.nextMethod)⟩

end JsProof.Test262.ResizeIteration

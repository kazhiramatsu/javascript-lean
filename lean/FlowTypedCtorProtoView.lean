import FlowTypedCtorProtoLookup
import ObjectTypedConstruction

/-! Allocate a view with an attached buffer or allocate two fresh
objects in sequence. Initialization runs only after the prototype is
resolved. This implementation permits arbitrary accessor programs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConstructorLookup
open Objects (Heap ObjectId)
open Objects.ConstructorRealm (Ops Default instanceObject)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Construction (Argument Geometry)
open ObjectEffect (Code)
open OrdinaryAccess (Dispatcher Dispatches)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {op : Ops S} {fire : Dispatcher S Q R}

def put (g : Geometry) (e : Element) (proto : ObjectId) : Code S Q R Witness :=
  .read fun h =>
    let (id,t) := h.allocate (instanceObject proto)
    .write t <|
      match g.attach with
      | some _ => .done (.normal (g.witness e id))
      | none => .read fun placed =>
        .write (placed.allocate {}).2 (.done (.normal (g.witness e id)))

theorem put_iff (g : Geometry) (e : Element) (proto : ObjectId) :
    Implements sys (put g e proto) (fun h => some (g.put e proto h)) := by
  intro h out t
  rw [put,Runs.read_iff]
  dsimp only
  rw [Runs.write_iff,Geometry.put]
  dsimp only
  cases g.attach with
  | some => rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
  | none => rw [Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

def finish (e : Element) (arg : Argument) (proto : ObjectId) : Code S Q R Witness :=
  match Objects.TypedArrays.Construction.layout e arg with
  | none => .blocked "unsupported typed array layout"
  | some g => put g e proto

theorem finish_iff (e : Element) (arg : Argument) (proto : ObjectId) :
    Implements sys (finish e arg proto) (Objects.TypedArrays.Construction.finish e arg proto) := by
  intro h out t
  rw [finish,Objects.TypedArrays.Construction.finish]
  cases Objects.TypedArrays.Construction.layout e arg with
  | none => exact Implements.blocked _
  | some g => exact put_iff g e proto

def construct (fire : Dispatcher S Q R) (op : Ops S) (e : Element) (fallback : Default)
    (target : Option ObjectId) (arg : Argument) : Code S Q R Witness :=
  match target with
  | none => .done .typeError
  | some id =>
    if arg.accepts then ObjectEffect.next (read fire op id fallback) (finish e arg)
    else .blocked "invalid primitive length"

theorem construct_iff (bridge : Dispatches sys fire op.calls) (e : Element) (fallback : Default)
    (target : Option ObjectId) (arg : Argument) :
    Implements sys (construct fire op e fallback target arg)
      (Objects.TypedArrays.Construction.run op e fallback target arg) := by
  cases target with
  | none => exact Implements.done _
  | some id =>
    intro h out t
    rw [construct,Objects.TypedArrays.Construction.run]
    cases arg.accepts with
    | false => exact Implements.blocked _
    | true => exact ObjectEffect.chain (read_iff bridge id fallback) (finish_iff e arg)

theorem constructed {m : Expansion (Heap S) Q R} (bridge : Dispatches (plain m) fire op.calls)
    {id : ObjectId} {fallback : Default} {e : Element} {arg : Argument}
    {h t : Heap S} {out : Objects.Completion Witness} :
    VM.Trace m (VM.start (construct fire op e fallback (some id) arg) h)
      (VM.start (.done out) t) ↔
      Objects.TypedArrays.Construction.Constructs op e fallback id arg h (out,t) :=
  VM.execution_iff.trans ((construct_iff bridge e fallback (some id) arg).trans
    Objects.TypedArrays.Construction.run_iff)

end JsProof.Flow.ConstructorLookup

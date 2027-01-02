import JSourcePushDenied
import JSourceGetterFound
import JSourceBoxLength

/-! All numeric own lengths whose writable bit is clear cause a TypeError, including zero. The receiver is an ordinary object. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

def Push.fixed (size : Number) := Descriptor.data (.primitive (.number size)) false false false

theorem Push.live (size : Number) : LiveDescriptor initial (Push.fixed size) := trivial

def Push.locked (size : Number) := Accessor.heap StringBox.name_valid (Push.live size)

theorem Push.ready (size : Number) :
    HeapReplay.Ready (Push.locked size) (WithStmt.pointer 1)
      (Accessor.table StringBox.name (Push.fixed size)) Accessor.label nilV :=
  Accessor.holder_ready StringBox.name_valid (Push.live size)

theorem Push.prepared (size : Number) : WithStmt.Prepared (Push.locked size).val 3 :=
  Accessor.final StringBox.name_valid (Push.live size)

theorem Push.present (size : Number) :
    Property.Present (Push.locked size) (WithStmt.pointer 1) F.lit27 (Push.fixed size) := by
  rw [StringBox.literal]
  have normal : Property.Ordinary (Accessor.table StringBox.name (Push.fixed size))
      Accessor.label nilV := by constructor <;> rfl
  exact normal.present (Push.ready size) StringBox.name_valid (Push.prepared size).state
    (by rw [Accessor.table,Object.own_put]; rfl)

theorem Push.readable (size : Number) :
    Property.Readable (Push.locked size) (WithStmt.pointer 1) := by
  constructor
  · rw [(Push.ready size).found]; rfl
  · rw [(Push.ready size).found]; rfl
  · unfold OrdinaryHas
    rw [(Push.ready size).found]
    rfl

theorem Push.methods (size : Number) :
    Property.Methods (Push.locked size) (WithStmt.pointer 1) := by
  constructor <;> rw [(Push.ready size).found] <;> rfl

def Push.failure (size : Number) :=
  TypeErrorBox.thrown (st := Push.locked size) (Push.prepared size).state (Push.prepared size).alloc

theorem Push.locked_call (size : Number) :
    Execution.Derives cfg (.expr (Push.locked size) cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
      out = Push.failure size := by
  let p : E .t_prim := ⟨num size,(Primitive.number size).typed⟩
  have field : slot (getObj (Push.locked size).val (loc 5)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]) := by
    unfold Push.locked
    rw [Accessor.builtin _ _ (by decide)]
    exact Push.method
  exact Push.denied (p := p) (Push.present size) (Push.readable size)
    (Push.methods size) (Push.prepared size).alloc rfl (by simp [addressOf,loc,T.ok]) field

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.live
#print axioms JsProof.JSCert.Source.Push.ready
#print axioms JsProof.JSCert.Source.Push.prepared
#print axioms JsProof.JSCert.Source.Push.present
#print axioms JsProof.JSCert.Source.Push.readable
#print axioms JsProof.JSCert.Source.Push.methods
#print axioms JsProof.JSCert.Source.Push.locked_call

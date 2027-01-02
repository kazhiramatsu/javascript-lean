import JSourcePushEffectWritable

/-! A concrete extensible receiver with a writable length can be initialized with any representable primitive. -/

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

variable {p : E .t_prim} {d : Values.Datum} {en co : Bool} {final : E .t_state}

def Push.openDescriptor (d : Datum) := Descriptor.data (.primitive d) true true true

theorem Push.allowed (d : Datum) : LiveDescriptor initial (Push.openDescriptor d) := trivial

def Push.start (d : Datum) := Accessor.heap StringBox.name_valid (Push.allowed d)

theorem Push.open_ready (d : Datum) :
    HeapReplay.Ready (Push.start d) (WithStmt.pointer 1)
      (Accessor.table StringBox.name (Push.openDescriptor d)) Accessor.label nilV :=
  Accessor.holder_ready StringBox.name_valid (Push.allowed d)

def Push.after (d : Datum) :=
  Property.edited (Push.open_ready d) StringBox.name_valid (.primitive d) (Push.stored d) true true

theorem Push.open_call (raw : p.val = .val (.primitive d))
    (cfg : Input) (cx : E .t_execution_ctx) :
    Property.Frame (Push.start d) (Push.after d) (WithStmt.pointer 1) StringBox.name ∧
    Property.readOwn (Push.after d).val (Heap.address 1) Objects.Assign.lengthKey =
      some (.data (Push.stored d) true true true) ∧
    (Push.after d = Push.start d ↔ Objects.Value.primitive d = Push.stored d) ∧
    ∀ out, Execution.Derives cfg (.expr (Push.start d) cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
      out.val = normalOut (Push.after d).val (num (Push.newSize d)) := by
  have normal : Property.Ordinary (Accessor.table StringBox.name (Push.openDescriptor d))
      Accessor.label nilV := by constructor <;> rfl
  have read : Property.Readable (Push.start d) (WithStmt.pointer 1) := by
    constructor
    · rw [(Push.open_ready d).found]; rfl
    · rw [(Push.open_ready d).found]; rfl
    · unfold OrdinaryHas
      rw [(Push.open_ready d).found]
      rfl
  have field : slot (getObj (Push.start d).val (loc 5)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]) := by
    unfold Push.start
    rw [Accessor.builtin _ _ (by decide)]
    exact Push.method
  have hit : (Accessor.table StringBox.name (Push.openDescriptor d)).own
      Objects.Assign.lengthKey = some (.data (.primitive d) true true true) := by
    change (Accessor.blank.put Objects.Assign.lengthKey _).own _ = _
    rw [Object.own_put]
    rfl
  exact Push.writable normal (Push.open_ready d)
    (Accessor.final StringBox.name_valid (Push.allowed d)).state read hit raw
    (addr := addressOf 5) (by simp [addressOf,loc,T.ok]) field cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.allowed
#print axioms JsProof.JSCert.Source.Push.open_ready
#print axioms JsProof.JSCert.Source.Push.open_call

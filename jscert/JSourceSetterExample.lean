import JSourceSetterBuiltin

/-! Three allocated heaps isolate a returning setter, a throwing setter
    and a getter without a setter. Every right-hand value is permitted. -/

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

variable {raised reply : E .t_out} {expr : E .t_ext_expr}
  {item : E .t_value} {returned : Objects.Value} {b : E .t_bool}
  {g : Option Nat} {en co : Bool} {n : Nat}

def Setter.echo := Descriptor.accessor none (some 66) true true

theorem Setter.echo_live : LiveDescriptor initial Setter.echo :=
  ⟨trivial,Accessor.reflector_live.1⟩

theorem Setter.methods (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    Property.Methods (Accessor.heap valid live) (addressOf 65538) := by
  constructor <;> rw [(Accessor.child_ready valid live).found] <;> rfl

theorem Setter.accepts (valid : Text.Valid word) (value : x.val.ok = true)
    (flag_ok : b.val.ok = true) :
    let s := Accessor.heap valid Setter.echo_live
    Execution.Derives cfg (.expr s cx
      (F.spec_object_put_4 (addressOf 65538) (HeapReplay.key valid) x b) out) ↔
      out = F.out_void_1 s := by
  intro s
  have heap := (Accessor.final valid Setter.echo_live).state
  have field : slot (getObj s.val (loc 66)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 66]) := by
    dsimp [s]
    rw [Accessor.builtin _ _ (by decide)]
    exact Accessor.initial_value
  exact Setter.success (returned:=.object 65538) (item:=WithStmt.boxed 2)
    (Accessor.path valid Setter.echo_live) heap (Setter.methods valid _) valid rfl value flag_ok
    (fun _ => Setter.identity_call (n:=2) heap.clean value field) heap
    (WithStmt.boxed_value 2) (.object (Receiver.child valid Setter.echo_live))

theorem Setter.throws (valid : Text.Valid word) (value : x.val.ok = true)
    (flag_ok : b.val.ok = true) :
    let s := Accessor.heap valid Accessor.onlySet_live
    let h := Accessor.final valid Accessor.onlySet_live
    Execution.Derives cfg (.expr s cx
      (F.spec_object_put_4 (addressOf 65538) (HeapReplay.key valid) x b) out) ↔
      out = TypeErrorBox.thrown h.state h.alloc := by
  intro s h
  have field : slot (getObj s.val (loc 73)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 73]) := by
    dsimp [s]
    rw [Accessor.builtin _ _ (by decide)]
    exact initial_thrower_call
  have path := Accessor.path valid Accessor.onlySet_live
  exact Setter.failure path h.state (Setter.methods valid _) valid rfl value flag_ok
    (fun _ => Setter.throw_call h.state h.alloc path.valid.2 value field)
    (Receiver.type_error h.state h.alloc)

theorem Setter.absent_setter (valid : Text.Valid word) (value : x.val.ok = true) :
    let s := Accessor.reflected valid
    let h := Accessor.final valid Accessor.reflector_live
    Execution.Derives cfg (.expr s cx (F.spec_object_put_4 (addressOf 65538)
      (HeapReplay.key valid) x (StringDefine.throwing strict)) out) ↔
      out = PutAttempt.last h.state h.alloc strict := by
  intro s h
  exact Setter.blocked (Accessor.path valid Accessor.reflector_live) h.state h.alloc
    (Setter.methods valid _) valid rfl value

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.echo_live
#print axioms JsProof.JSCert.Source.Setter.methods
#print axioms JsProof.JSCert.Source.Setter.accepts
#print axioms JsProof.JSCert.Source.Setter.throws
#print axioms JsProof.JSCert.Source.Setter.absent_setter

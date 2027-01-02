import JSourcePushGetterInsert

/-! Construct the missing-property certificate from the actual cell contents on each link. -/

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

variable {field : Text}

theorem Accessor.parent_chain (valid : Text.Valid word)
    (live : LiveDescriptor initial desc) (apart : field ≠ word)
    (unlisted : Inherited.own 61 field = none) :
    ChainMiss (Accessor.heap valid live).val field (loc 65537) := by
  have ready := Accessor.base_ready valid live
  have holder := Accessor.holder_ready valid live
  have empty := Accessor.apart apart desc
  refine .next (FreshPut.vacant holder rfl rfl empty) (i := 61) ?_
    (.root (FreshPut.vacant ready rfl rfl unlisted) ?_)
  · change slot (getObj _ (addressOf 65537).val) _ = _
    rw [holder.found]
    rfl
  · change slot (getObj _ (addressOf 61).val) _ = _
    rw [ready.found]
    rfl

theorem Accessor.child_gap (valid : Text.Valid word)
    (live : LiveDescriptor initial desc) (apart : field ≠ word)
    (unlisted : Inherited.own 61 field = none) :
    FreshPut.Room (Accessor.heap valid live) (addressOf 65538)
      Accessor.child Accessor.label nilV field 65537 := by
  have ready := Accessor.child_ready valid live
  have ordinary : Property.Ordinary Accessor.child Accessor.label nilV := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨ready,(Accessor.final valid live).state,ordinary.methods ready,ordinary.define,
    rfl,by rw [ready.found]; rfl,Accessor.parent_chain valid live apart unlisted⟩

def Push.zeroValue := Objects.Value.primitive (.number .posZero)

def Push.afterGet (valid : Text.Valid word) :=
  (Accessor.child_ready valid Push.getter_live).put StringBox.name_valid (.fresh Push.zeroValue)

theorem Push.add_length (valid : Text.Valid word) (apart : StringBox.name ≠ word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Push.beforeGet valid
    let t := Push.afterGet valid
    Property.Frame s t (WithStmt.pointer 2) StringBox.name ∧
    Property.readOwn t.val (Heap.address 2) Objects.Assign.lengthKey = some (.fresh Push.zeroValue) ∧
    t ≠ s ∧
    ∀ out, Execution.Derives cfg (.expr s cx
      (F.spec_object_put_4 (WithStmt.pointer 2) F.lit27
        (Push.length (Push.argument false)) F.throw_true_0) out) ↔
      out.val = normalOut t.val emptyRV := by
  intro s t
  have room := Accessor.child_gap valid Push.getter_live apart Push.no_length
  have empty : Vacant s.val (Heap.address 2) StringBox.name :=
    FreshPut.vacant room.ready rfl rfl rfl
  have enabled : F.throw_true_0.val.ok = true := by rw [Property.throwing]; simp [yes,flag,T.ok]
  have value : (Push.length (Push.argument false)).val = .val Push.zeroValue :=
    Push.length_value (Push.input_value false)
  have live : Typed.Invariant.Value s.val (.val Push.zeroValue) := .primitive (.number _)
  rw [StringBox.literal]
  exact FreshPut.insert room empty StringBox.name_valid enabled value live cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.parent_chain
#print axioms JsProof.JSCert.Source.Accessor.child_gap
#print axioms JsProof.JSCert.Source.Push.add_length

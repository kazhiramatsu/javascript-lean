import JSourcePushGetterEffects

/-! Compose the read with arbitrary verified successor code and exhibit a complete block that observes the new descriptor. -/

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

def Receiver.pair (a b : E .t_stat) :=
  F.stat_block_1 (F.sym41 (F.sym47 a F.nil_0) (F.sym47 b F.nil_0))

/-- This rule composes arbitrary exact statements. A tail that returns
    empty retains the earlier value according to UpdateEmpty. -/
theorem Receiver.pair_effect {a b : E .t_stat} {q : T}
    (first : Effect cfg st.val cx.val a.val post.val (Concrete.result "normal" (.val v)))
    (live : Typed.Invariant.Value post.val (.val v))
    (second : Effect cfg post.val cx.val b.val final.val q) :
    Effect cfg st.val cx.val (Receiver.pair a b).val final.val (Sequence.fill (.val v) q) := by
  have base := Sequence.singleton_block first
  have block := base.then_do (.inr live) second
  have raw : (F.sym47 a F.nil_0).val = ls [a.val] := Sequence.singleton_list first.source.clean
  have code := Sequence.block_code (Sequence.append_code (last := b) raw base.syntaxOK
    second.source) block.syntaxOK
  unfold Receiver.pair
  rw [code]
  exact block.effect

theorem Receiver.statement_iff {a : E .t_stat} {q : T}
    (effect : Effect cfg st.val cx.val a.val post.val q) :
    Execution.Derives cfg (.stat st cx a out) ↔ out.val = done post.val q := by
  exact ⟨fun d => effect.force (run d),fun h =>
    Runs.typed (effect.execution_iff.mpr h)⟩

theorem Push.getter_prefix (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) :
    Effect cfg (Push.beforeGet valid.1).val (Receiver.context 65538 strict).val
      (Receiver.command valid.1 dot).val (Push.afterGet valid.1).val
      (Concrete.result "normal" (num .posZero)) := by
  have frame := (Push.getter_frame valid.1 apart cfg (Receiver.context 65538 strict)).1
  exact Receiver.value_effect valid (Accessor.final valid.1 Push.getter_live).state
    (Receiver.child valid.1 Push.getter_live) frame.state frame.later
    (v := Push.zeroValue) (.primitive (.number _))
    (Push.getter_statement valid apart cfg strict dot)

theorem Push.getter_then {tail : E .t_stat} {q : T}
    (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (next : Effect cfg (Push.afterGet valid.1).val (Receiver.context 65538 strict).val tail.val
      final.val q) :
    Effect cfg (Push.beforeGet valid.1).val (Receiver.context 65538 strict).val
      (Receiver.pair (Receiver.command valid.1 dot) tail).val final.val
      (Sequence.fill (num .posZero) q) := by
  exact Receiver.pair_effect (v := Push.zeroValue)
    (Push.getter_prefix valid apart cfg strict dot) (.primitive (.number _)) next

def Push.observe (valid : Text.Valid word) (dot named : Bool) :=
  Receiver.pair (Receiver.command valid dot) (Receiver.command StringBox.name_valid named)

theorem Push.observe_effect (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot named : Bool) :
    Effect cfg (Push.beforeGet valid.1).val (Receiver.context 65538 strict).val
      (Push.observe valid.1 dot named).val (Push.afterGet valid.1).val
      (Concrete.result "normal" (num .posZero)) := by
  have frame := (Push.getter_frame valid.1 apart cfg (Receiver.context 65538 strict)).1
  have self := frame.later.object 65538 (Receiver.child valid.1 Push.getter_live)
  have next := Receiver.value_effect Push.length_representable frame.state self frame.state
    (.refl _) (v := Push.zeroValue) (.primitive (.number _))
    (Push.read_statement valid.1 apart cfg strict named)
  exact Push.getter_then (dot := dot) valid apart next

theorem Push.observe_iff (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot named : Bool) (out : E .t_out) :
    Execution.Derives cfg (.stat (Push.beforeGet valid.1) (Receiver.context 65538 strict)
      (Push.observe valid.1 dot named) out) ↔
      out.val = normalOut (Push.afterGet valid.1).val (num .posZero) :=
  Receiver.statement_iff (Push.observe_effect valid apart cfg strict dot named)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.pair_effect
#print axioms JsProof.JSCert.Source.Receiver.statement_iff
#print axioms JsProof.JSCert.Source.Push.getter_prefix
#print axioms JsProof.JSCert.Source.Push.getter_then
#print axioms JsProof.JSCert.Source.Push.observe_effect
#print axioms JsProof.JSCert.Source.Push.observe_iff

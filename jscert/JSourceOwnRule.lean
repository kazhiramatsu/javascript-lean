import JSourceOwnIndex
import JSourceReplayCarry

/-! A separate replacement for the character-selection part of the
    string method. No changes to the reference or execution relations.
    A table hit is carried unchanged. A miss requires the original
    conversion rules at their actual outputs; the sole numerical edit
    is unsigned conversion plus the explicit 2^32-1 domain guard. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

structure StringOwn.Layout (st : E .t_state) (l : E .t_object_loc) (o : Object)
    (c m : T) (str : Text) : Prop where
  ready : HeapReplay.Ready st l o c m
  method : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_string"
  contents : slot (record o c m) "object_prim_value_" = present (units str)
  text : Text.Valid str
  bound : str.length ≤ Arrays.maxLength

/-- The comparison, substring and descriptor are the original typed
    operators. The index is a natural obtained from the new recognizer. -/
inductive StringOwn.Character (st : E .t_state) (s : E .t_string) (i : Nat) : Getter → Prop
  | outside (h : holds (F.sym49 (F.String_length_1 s) (ByteIndex.integer i))) :
      Character st s i (F.ret_2 st F.full_descriptor_undef_0)
  | inside (h : holds (F.sym50 (F.String_length_1 s) (ByteIndex.integer i))) :
      Character st s i (F.ret_2 st (characterAt s (ByteIndex.integer i)))

inductive StringOwn.Route (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (k : E .t_string) (prior : Getter) : Getter → Prop
  | table (d : Descriptor) (hit : prior.val = answer st.val (.attr d)) :
      Route cfg st cx l k prior prior
  | changed (miss : prior.val = getter st.val) (casts : StringOwn.Casts cfg st cx k)
      (stopped : StringOwn.index k = none) :
      Route cfg st cx l k prior (F.ret_2 st F.full_descriptor_undef_0)
  | indexed {i : Nat} {s : E .t_string} {out : Getter}
      (miss : prior.val = getter st.val) (casts : StringOwn.Casts cfg st cx k)
      (found : StringOwn.index k = some i) (payload : holds (F.object_prim_value_3 st l s))
      (read : StringOwn.Character st s i out) :
      Route cfg st cx l k prior out

/-- Replacement judgment with the same inputs and reply as the original
    string [[GetOwnProperty]] call. Its entry performs the actual method
    test and requires an ordinarily derived child on the original heap. -/
def StringOwn.Derives (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (k : E .t_string) (out : Getter) : Prop :=
  (∃ table cls methods payload, StringOwn.Layout st l table cls methods payload) ∧
  (∃ word : Text, k.val = units word ∧ Text.Valid word) ∧
  holds (F.object_method_4 F.object_get_own_prop__0 st l F.builtin_get_own_prop_string_0) ∧
  ∃ prior, StringOwn.Probe cfg st cx l k prior ∧ StringOwn.Route cfg st cx l k prior out

def StringOwn.atIndex (st : E .t_state) (s : E .t_string) (i : Nat) : Getter :=
  if (F.sym49 (F.String_length_1 s) (ByteIndex.integer i)).val == yes then
    F.ret_2 st F.full_descriptor_undef_0
  else F.ret_2 st (characterAt s (ByteIndex.integer i))

/-- An evaluator for the validated heap view. The record and primitive
    string are uniquely fixed by the supplied layout. -/
def StringOwn.run (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word) : Getter :=
  match o.own (.string word) with
  | some d => F.ret_2 st (F.full_descriptor_some_1 (HeapReplay.attribute d))
  | none =>
    match StringOwn.index (HeapReplay.key valid) with
    | none => F.ret_2 st F.full_descriptor_undef_0
    | some i => StringOwn.atIndex st (ByteIndex.asString str layout.text) i

variable {s : E .t_string} {i : Nat}

theorem StringOwn.reads (st : E .t_state) (h : s.val = units str) (i : Nat) :
    StringOwn.Character st s i (StringOwn.atIndex st s i) := by
  unfold StringOwn.atIndex
  split
  next outside => exact .outside ((T.beq_iff _ _).mp outside)
  next inside =>
    apply StringOwn.Character.inside
    have hk : (ByteIndex.integer i).val = .z i := rfl
    apply (boundsGt (stringLength h) hk).mpr
    exact Int.lt_of_not_ge (fun h' => inside ((T.beq_iff _ _).mpr
      ((boundsLe (stringLength h) hk).mpr h')))

theorem StringOwn.read_result (safe : st.val.ok = true) (h : s.val = units str)
    (read : StringOwn.Character st s i out) : out.val = ByteIndex.reply st.val str i := by
  have hk : (ByteIndex.integer i).val = .z i := rfl
  cases read with
  | outside test => exact ByteIndex.absent_reply safe ((boundsLe (stringLength h) hk).mp test)
  | inside test =>
    exact ByteIndex.present_reply safe h hk ((boundsGt (stringLength h) hk).mp test)

theorem StringOwn.emitted (safe : st.val.ok = true) (d : Descriptor) :
    (F.ret_2 st (F.full_descriptor_some_1 (HeapReplay.attribute d))).val =
    answer st.val (.attr d) := by
  change op {} "ret" [st.val,op {} "full_descriptor_some" [.attr d]] = _
  have good : (T.attr d).ok = true := by simp [T.ok]
  rw [compute_eq (v := .attr d) r287 (single_ok good) rfl]
  exact compute_eq r486 (both_ok safe good) rfl

theorem StringOwn.returns (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) (StringOwn.run layout valid) := by
  refine ⟨⟨o,c,m,str,layout⟩,⟨word,rfl,valid⟩,layout.ready.method (node_eq (xs := []) r343 rfl)
    (node_eq (xs := []) r133 rfl) layout.method,?_⟩
  unfold StringOwn.run
  cases entry : o.own (.string word) with
  | some d =>
    have emit := StringOwn.emitted layout.ready.state d
    exact ⟨_,(StringOwn.probe_iff layout.ready valid).mpr (by rw [entry]; exact emit),
      .table d emit⟩
  | none =>
    obtain ⟨prior,proof⟩ := StringOwn.probe_exists cfg cx layout.ready valid
    have hit := StringOwn.probe_result layout.ready valid proof
    rw [entry] at hit
    have cast := StringOwn.casts cfg st cx (HeapReplay.key valid)
    refine ⟨prior,proof,?_⟩
    cases k : StringOwn.index (HeapReplay.key valid) with
    | none => exact .changed hit cast k
    | some i =>
      exact .indexed hit cast k (StringReplay.primitive layout.ready layout.text layout.contents)
        (StringOwn.reads st (str := str) rfl i)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.reads
#print axioms JsProof.JSCert.Source.StringOwn.read_result
#print axioms JsProof.JSCert.Source.StringOwn.emitted
#print axioms JsProof.JSCert.Source.StringOwn.returns

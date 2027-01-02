import JSourceReceiverApply

/-! For each concrete heap discharge the side conditions of the lift,
    then compare both strictness modes and both member forms with the
    same Test262 observation. Uniqueness follows from the single
    computed observation, independently of the chosen syntax. -/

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


variable {sample : Accessor.Example}

theorem Receiver.ready (sample : Accessor.Example) (valid : Text.Valid word) :
    StateOK (sample.start valid).val ∧
      IsObj (getObj (sample.start valid).val (loc 65538)) := by
  cases sample with
  | identity =>
    exact ⟨(Accessor.final valid Accessor.reflector_live).state,
      Receiver.child valid Accessor.reflector_live⟩
  | restricted =>
    exact ⟨(Accessor.final valid Accessor.restricted_live).state,
      Receiver.child valid Accessor.restricted_live⟩
  | noGetter =>
    exact ⟨(Accessor.final valid Accessor.onlySet_live).state,
      Receiver.child valid Accessor.onlySet_live⟩

theorem Receiver.admissible (valid : Text.Valid word)
    (get : Execution.Derives cfg (.expr (sample.start valid) cx
      (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)) out)) :
    Receiver.Admissible out := by
  cases sample with
  | identity =>
    have image := ((Accessor.child_get valid cfg cx).2.1 out).mp get
    exact Receiver.normal (Receiver.ready .identity valid).1.clean
      (x := WithStmt.boxed 2) (WithStmt.boxed_value 2) image
  | restricted =>
    have ready := Accessor.final valid Accessor.restricted_live
    have image := ((Accessor.denied valid cfg cx).2.1 out).mp get
    have same : out = TypeErrorBox.thrown ready.state ready.alloc :=
      Subtype.ext (image.trans (TypeErrorBox.abrupt ready.state ready.alloc).symm)
    exact .inl (same.symm ▸ Receiver.type_error ready.state ready.alloc)
  | noGetter =>
    have image := ((Accessor.setter_only valid cfg cx).2 out).mp get
    exact Receiver.normal (Receiver.ready .noGetter valid).1.clean
      (x := F.value_prim_1 F.undef_0) Accessor.undefined image

def Receiver.Run (sample : Accessor.Example) (valid : Text.Representable word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :=
  Execution.Derives cfg (.stat (sample.start valid.1) (Receiver.context 65538 strict)
    (F.stat_expr_1 (Receiver.access (HeapReplay.key valid.1) dot)) out)

theorem Receiver.iff (sample : Accessor.Example) (valid : Text.Representable word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    Receiver.Run sample valid cfg strict dot out ↔
      Execution.Derives cfg (.expr (sample.start valid.1) (Receiver.context 65538 strict)
        (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid.1)) out) := by
  obtain ⟨state,self⟩ := Receiver.ready sample valid.1
  have target := Receiver.target state self (key := HeapReplay.key valid.1)
    rfl valid cfg strict dot
  exact Receiver.lift (e := Receiver.access (HeapReplay.key valid.1) dot)
    target state rfl rfl (fun _ => Receiver.admissible valid.1)

theorem Receiver.agreement (sample : Accessor.Example) (valid : Text.Representable word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    Receiver.Run sample valid cfg strict dot out ↔
      ∃ result, Objects.get sample.run (sample.graph word) 2 (.string word) (.object 2) 2 =
        some result ∧ Accessor.project (sample.start valid.1) result.1 = some out.val :=
  (Receiver.iff sample valid cfg strict dot out).trans
    (sample.agreement valid.1 cfg (Receiver.context 65538 strict) out)

theorem Receiver.common (sample : Accessor.Example) (valid : Text.Representable word) :
    ∃ answer : E .t_out, ∀ (cfg : Input) (strict dot : Bool) (out : E .t_out),
      Receiver.Run sample valid cfg strict dot out ↔ out = answer := by
  obtain ⟨chosen,run⟩ := sample.produced valid.1 {} (Receiver.context 65538 false)
  obtain ⟨result,read,image⟩ := (sample.agreement valid.1 {} _ _).mp run.execution
  refine ⟨chosen,?_⟩
  intro cfg strict dot out
  rw [Receiver.agreement]
  constructor
  · rintro ⟨result',got,observed⟩
    cases Option.some.inj (read.symm.trans got)
    exact Subtype.ext (Option.some.inj (observed.symm.trans image))
  · rintro rfl
    exact ⟨result,read,image⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.ready
#print axioms JsProof.JSCert.Source.Receiver.admissible
#print axioms JsProof.JSCert.Source.Receiver.iff
#print axioms JsProof.JSCert.Source.Receiver.agreement
#print axioms JsProof.JSCert.Source.Receiver.common

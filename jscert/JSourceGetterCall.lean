import JSourceGetterPath

/-! Recover the actual call slot. A well-formed object address does
    not by itself witness callability. The selected implementation
    receives the original receiver and the same empty argument list. -/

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

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


theorem Accessor.empty_args : (@F.nil_0 .t_value).val = nilV :=
  compute_eq (k:="nil") (xs:=[]) r321 rfl rfl

theorem Accessor.empty_clean : (@F.nil_0 .t_value).val.ok = true := by
  rw [Accessor.empty_args]
  exact atom_clean _

theorem Accessor.method {impl : E .t_call} (heap : st.val.ok = true) (addr : fn.val.ok = true) :
    holds (F.object_method_4 F.object_call__0 st fn (F.Some_1 impl)) ↔
      impl.val.ok = true ∧ slot (getObj st.val fn.val) "object_call_" = present impl.val := by
  change op {} "object_method" [F.object_call__0.val,st.val,fn.val,(F.Some_1 impl).val] = yes ↔ _
  have tag : F.object_call__0.val = atom "object_call_" := node_eq (xs:=[]) r327 rfl
  rw [tag,Script.Global.method]
  constructor
  · rintro ⟨all,slotEq⟩
    simp only [List.all_cons,Bool.and_eq_true] at all
    have ok := single_arg (show (op {} "Some" [impl.val]).ok = true from all.2.2.2.1)
    exact ⟨ok,slotEq.symm.trans (node_eq r70 (single_ok ok))⟩
  · rintro ⟨ok,eq⟩
    have someEq : (F.Some_1 impl).val = present impl.val := node_eq r70 (single_ok ok)
    rw [someEq]
    exact ⟨Catch.four_ok (atom_clean _) heap addr (by simp [present,T.ok,ok]),eq.symm⟩

theorem Accessor.dispatch_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) (heap : st.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver argv) out) ↔
      ∃ impl : E .t_call, impl.val.ok = true ∧
        slot (getObj st.val fn.val) "object_call_" = present impl.val ∧
        Execution.Derives cfg (.expr st cx (F.spec_call_1_4 impl fn receiver argv) out) := by
  constructor
  · intro ran
    have code : (F.spec_call_3 fn receiver argv).val =
        .node "spec_call" [fn.val,receiver.val,argv.val] := by
      change op {} "spec_call" [fn.val,receiver.val,argv.val] = _
      exact node_eq r543 (by simp [addr,clean,args_ok])
    generalize F.spec_call_3 fn receiver argv = expr at ran code
    cases Script.GetterSteps.at_spec_call ran code (quiet rfl) with
    | red_spec_call _ _ target impl this args _ guard child =>
      obtain ⟨targetEq,thisEq,argsEq⟩ := triple (unwrap r543 code).2
      have h1 : target = fn := Subtype.ext targetEq
      have h2 : this = receiver := Subtype.ext thisEq
      have h3 : args = argv := Subtype.ext argsEq
      subst target this args
      obtain ⟨ok,field⟩ := (Accessor.method heap addr).mp guard
      exact ⟨impl,ok,field,child⟩
  · rintro ⟨impl,ok,field,child⟩
    exact .red_spec_call st cx fn impl receiver argv out
      ((Accessor.method heap addr).mpr ⟨ok,field⟩) child

theorem Accessor.dispatch (heap : st.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver F.nil_0) out) ↔
      ∃ impl : E .t_call, impl.val.ok = true ∧
        slot (getObj st.val fn.val) "object_call_" = present impl.val ∧
        Execution.Derives cfg (.expr st cx (F.spec_call_1_4 impl fn receiver F.nil_0) out) :=
  Accessor.dispatch_args (argv:=F.nil_0) Accessor.empty_clean heap addr clean

theorem Accessor.not_callable (heap : st.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) (abs : slot (getObj st.val fn.val) "object_call_" = absent) :
    ¬ Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver F.nil_0) out) := by
  intro ran
  obtain ⟨_,_,slotEq,_⟩ := (Accessor.dispatch heap addr clean).mp ran
  rw [abs] at slotEq
  exact (by decide : ("None" : String) ≠ "Some") (T.node.inj slotEq).1

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.empty_args
#print axioms JsProof.JSCert.Source.Accessor.empty_clean
#print axioms JsProof.JSCert.Source.Accessor.method
#print axioms JsProof.JSCert.Source.Accessor.dispatch_args
#print axioms JsProof.JSCert.Source.Accessor.dispatch
#print axioms JsProof.JSCert.Source.Accessor.not_callable

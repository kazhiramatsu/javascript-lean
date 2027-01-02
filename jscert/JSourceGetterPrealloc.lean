import JSourceGetterCall
import JAccessorSite

/-! Eliminate the ordinary and bound call branches when the heap
    actually contains a preallocated call slot. The function address
    and the built-in identity are distinct parameters. -/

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


variable {builtin : E .t_prealloc}

theorem Accessor.impl (good : builtin.val.ok = true) :
    (F.call_prealloc_1 builtin).val = .node "call_prealloc" [builtin.val] :=
  node_eq r141 (single_ok good)

theorem Accessor.prealloc_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) (good : builtin.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_1_4 (F.call_prealloc_1 builtin) fn receiver argv) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3 builtin receiver argv) out) := by
  refine ⟨?_,fun child => .red_spec_call_1_prealloc st cx builtin fn receiver argv out child⟩
  intro ran
  have code : (F.spec_call_1_4 (F.call_prealloc_1 builtin) fn receiver argv).val =
      .node "spec_call_1" [.node "call_prealloc" [builtin.val],fn.val,receiver.val,argv.val] := by
    change op {} "spec_call_1" [(F.call_prealloc_1 builtin).val,fn.val,
      receiver.val,argv.val] = _
    rw [Accessor.impl good]
    exact node_eq r544 (Catch.four_ok (by simp [T.ok,good]) addr clean args_ok)
  generalize F.spec_call_1_4 (F.call_prealloc_1 builtin) fn receiver argv = expr at ran code
  cases Script.GetterSteps.at_spec_call_1 ran code (quiet rfl) with
  | red_spec_call_1_default =>
    exact False.elim ((by decide : ("call_default" : String) ≠ "call_prealloc")
      (unwrap r140 (List.cons.inj (unwrap r544 code).2).1).1)
  | red_spec_call_1_after_bind_full =>
    exact False.elim ((by decide : ("call_after_bind" : String) ≠ "call_prealloc")
      (unwrap r139 (List.cons.inj (unwrap r544 code).2).1).1)
  | red_spec_call_1_prealloc _ _ other _ this args _ child =>
    obtain ⟨slotEq,_,thisEq,argsEq⟩ := Catch.quad (unwrap r544 code).2
    have h1 : other = builtin := Subtype.ext (List.cons.inj (unwrap r141 slotEq).2).1
    have h2 : this = receiver := Subtype.ext thisEq
    have h3 : args = argv := Subtype.ext argsEq
    subst other this args
    exact child

theorem Accessor.prealloc (good : builtin.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_1_4 (F.call_prealloc_1 builtin) fn receiver F.nil_0) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3 builtin receiver F.nil_0) out) :=
  Accessor.prealloc_args (argv:=F.nil_0) Accessor.empty_clean good addr clean

theorem Accessor.builtin_call_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) (heap : st.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) (good : builtin.val.ok = true)
    (field : slot (getObj st.val fn.val) "object_call_" =
      present (.node "call_prealloc" [builtin.val])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver argv) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3 builtin receiver argv) out) := by
  rw [Accessor.dispatch_args args_ok heap addr clean,
    ← Accessor.prealloc_args (fn:=fn) args_ok good addr clean]
  rw [← Accessor.impl good] at field
  constructor
  · rintro ⟨impl,_,eq,child⟩
    have same : impl = F.call_prealloc_1 builtin :=
      Subtype.ext (List.cons.inj (T.node.inj (eq.symm.trans field)).2).1
    subst impl
    exact child
  · intro child
    exact ⟨_,by rw [Accessor.impl good]; simp [T.ok,good],field,child⟩



theorem Accessor.builtin_call (heap : st.val.ok = true) (addr : fn.val.ok = true)
    (clean : receiver.val.ok = true) (good : builtin.val.ok = true)
    (field : slot (getObj st.val fn.val) "object_call_" =
      present (.node "call_prealloc" [builtin.val])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver F.nil_0) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3 builtin receiver F.nil_0) out) :=
  Accessor.builtin_call_args (argv:=F.nil_0) Accessor.empty_clean heap addr clean good field

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.impl
#print axioms JsProof.JSCert.Source.Accessor.prealloc_args
#print axioms JsProof.JSCert.Source.Accessor.prealloc
#print axioms JsProof.JSCert.Source.Accessor.builtin_call_args
#print axioms JsProof.JSCert.Source.Accessor.builtin_call

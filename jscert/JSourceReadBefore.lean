import JSourceReadSource

/-! Decompose the prior Execution rule down to the same two
    continuations as StringGet.Call. No assumption on the answer
    is needed to identify the exact differing child. -/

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

def StringGet.Prior (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (r : Getter) : Prop :=
  ∃ own : Getter, Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) own) ∧
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2_3 l key own) r)

def StringGet.Historical (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (out : E .t_out) : Prop :=
  ∃ r : Getter, StringGet.Prior cfg st cx l key r ∧
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2_2 l r) out)

theorem StringGet.initial
    (name : key.val = units word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_1"
      [atom "builtin_get_prop_default",l.val,units word]) :
    StringGet.Prior cfg st cx l key r := by
  cases at_spec_object_get_prop_1 run code (quiet rfl) with
  | red_spec_object_get_prop_1_default _ _ ptr k reply _ first next =>
    obtain ⟨_,locEq,keyEq⟩ := triple (unwrap r836 code).2
    have pointer : ptr = l := Subtype.ext locEq
    have same : k = key := Subtype.ext (keyEq.trans name.symm)
    subst ptr k
    exact ⟨reply,first,next⟩

theorem StringGet.before_property (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop" [l.val,units word]) :
    StringGet.Prior cfg st cx l key r := by
  cases at_spec_object_get_prop run code (quiet rfl) with
  | red_spec_object_get_prop _ _ ptr k impl _ checked next =>
    obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r835 code).2
    have g : op {} "object_method"
        [F.object_get_prop__0.val,st.val,ptr.val,impl.val] = yes := checked
    have tag : F.object_get_prop__0.val = atom "object_get_prop_" :=
      node_eq (xs:=[]) r345 rfl
    rw [locEq,tag] at g
    have selected := ((method _ _ _ _).mp g).2
    rw [ready.found] at selected
    apply StringGet.initial name next
    change op {} "spec_object_get_prop_1" [impl.val,ptr.val,k.val] = _
    rw [selected,locEq,keyEq]
    exact node_eq r836 (three_ok (atom_clean "builtin_get_prop_default")
      ready.pointer (text_clean _))

theorem StringGet.before_access (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_1" [atom "builtin_get_default",(F.value_object_1 l).val,l.val,units word]) :
    StringGet.Historical cfg st cx l key out := by
  cases at_spec_object_get_1 run code (quiet rfl) with
  | red_spec_object_get_1_default _ _ receiver ptr k property _ first next =>
    obtain ⟨recv,locEq,keyEq⟩ := triple (List.cons.inj (unwrap r829 code).2).2
    have same : receiver = F.value_object_1 l := Subtype.ext recv
    subst receiver
    refine ⟨property,?_,next⟩
    apply StringGet.before_property ready name first
    change op {} "spec_object_get_prop" [ptr.val,k.val] = _
    rw [locEq,keyEq]
    exact node_eq r835 (both_ok ready.pointer (text_clean _))
  | red_spec_object_get_args_obj =>
    have eq := (List.cons.inj (unwrap r829 code).2).1
    exact False.elim ((by decide : ("builtin_get_args_obj" : String) ≠ "builtin_get_default")
      (unwrap r128 eq).1)
  | red_spec_object_get_1_function =>
    have eq := (List.cons.inj (unwrap r829 code).2).1
    exact False.elim ((by decide : ("builtin_get_function" : String) ≠ "builtin_get_default")
      (unwrap r130 eq).1)

theorem StringGet.prior (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) :
    StringGet.Historical cfg st cx l key out := by
  have code : (F.spec_object_get_2 l key).val = .node "spec_object_get" [l.val,units word] := by
    change op {} "spec_object_get" [l.val,key.val] = _
    rw [name]
    exact node_eq r828 (both_ok ready.pointer (text_clean _))
  generalize F.spec_object_get_2 l key = p at code run
  cases at_spec_object_get run code (quiet rfl) with
  | red_spec_object_get _ _ ptr k impl _ checked next =>
    obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r828 code).2
    have g : op {} "object_method" [F.object_get__0.val,st.val,ptr.val,impl.val] = yes := checked
    have tag : F.object_get__0.val = atom "object_get_" := node_eq (xs:=[]) r342 rfl
    rw [locEq,tag] at g
    have selected : impl.val = atom "builtin_get_default" := by
      have got := ((method _ _ _ _).mp g).2
      rw [ready.found] at got
      exact got
    apply StringGet.before_access ready name next
    change op {} "spec_object_get_1" [impl.val,op {} "value_object" [ptr.val],ptr.val,k.val] =
      .node _ [_,op {} "value_object" [l.val],_,_]
    rw [selected,locEq,keyEq,ptr_node ready.pointer]
    have safe : (Concrete.asVal l.val).ok = true := by
      have h := ready.pointer
      generalize l.val = ptr at h ⊢
      cases ptr <;> first | exact h | simp [Concrete.asVal,T.ok,num]
    exact node_eq r829 (by simp [atom_clean,safe,ready.pointer,text_clean])

theorem StringGet.history_iff (heap : StringGet.Heap st l o str) (name : key.val = units word) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      StringGet.Historical cfg st cx l key out := by
  refine ⟨StringGet.prior heap.layout.ready name,?_⟩
  rintro ⟨r,⟨own,first,middle⟩,last⟩
  have methods := DataGet.string heap.layout.ready
  refine .red_spec_object_get st cx l key _ _ methods.get ?_
  refine .red_spec_object_get_1_default st cx _ l key _ _ ?_ last
  refine .red_spec_object_get_prop st cx l key _ _ methods.property ?_
  exact .red_spec_object_get_prop_1_default st cx l key _ _ first middle

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.initial
#print axioms JsProof.JSCert.Source.StringGet.before_property
#print axioms JsProof.JSCert.Source.StringGet.before_access
#print axioms JsProof.JSCert.Source.StringGet.prior
#print axioms JsProof.JSCert.Source.StringGet.history_iff

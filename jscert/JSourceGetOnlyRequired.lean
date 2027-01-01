import JSourceGetOnlyHeap

/-! A read cannot skip the property's own lookup. Project the actual
    subderivation before imposing any hypothesis on its result or on
    the prototype. This also covers inputs with no own answer. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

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

def UniqueGet.Prior (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) :=
  ∃ r : Getter, Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) r)

theorem UniqueGet.initial
    (name : key.val = units word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_1"
      [atom "builtin_get_prop_default",l.val,units word]) :
    UniqueGet.Prior cfg st cx l key := by
  cases at_spec_object_get_prop_1 run code (quiet rfl) with
  | red_spec_object_get_prop_1_default _ _ ptr k reply _ first _ =>
    obtain ⟨_,locEq,keyEq⟩ := triple (unwrap r836 code).2
    have pointer : ptr = l := Subtype.ext locEq
    have same : k = key := Subtype.ext (keyEq.trans name.symm)
    subst ptr k
    exact ⟨reply,first⟩

theorem UniqueGet.before_property (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop" [l.val,units word]) :
    UniqueGet.Prior cfg st cx l key := by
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
    apply UniqueGet.initial name next
    change op {} "spec_object_get_prop_1" [impl.val,ptr.val,k.val] = _
    rw [selected,locEq,keyEq]
    exact node_eq r836 (three_ok (atom_clean "builtin_get_prop_default")
      ready.pointer (text_clean _))

theorem UniqueGet.before_access (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_1" [atom "builtin_get_default",x,l.val,units word]) :
    UniqueGet.Prior cfg st cx l key := by
  cases at_spec_object_get_1 run code (quiet rfl) with
  | red_spec_object_get_1_default _ _ _ ptr k _ _ first _ =>
    obtain ⟨_,locEq,keyEq⟩ := triple (List.cons.inj (unwrap r829 code).2).2
    apply UniqueGet.before_property ready name first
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

theorem UniqueGet.prior (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (name : key.val = units word)
    (run : Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) :
    UniqueGet.Prior cfg st cx l key := by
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
    apply UniqueGet.before_access (x:=Concrete.asVal l.val) ready name next
    change op {} "spec_object_get_1" [impl.val,op {} "value_object" [ptr.val],ptr.val,k.val] = _
    rw [selected,locEq,keyEq,ptr_node ready.pointer]
    have safe : (Concrete.asVal l.val).ok = true := by
      have h := ready.pointer
      generalize l.val = ptr at h ⊢
      cases ptr <;> first | exact h | simp [Concrete.asVal,T.ok,num]
    exact node_eq r829 (by simp [atom_clean,safe,ready.pointer,text_clean])

theorem UniqueGet.required (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (name : key.val = units word) (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) :
    ∃ d, UniqueGet.answerAt o str word = some d := by
  obtain ⟨_,own⟩ := UniqueGet.prior layout.ready name run
  obtain ⟨d,got,_⟩ := UniqueGet.forced layout valid own (by
    change op {} "spec_object_get_own_prop" [l.val,key.val] = _
    rw [name]
    exact node_eq r832 (both_ok layout.ready.pointer (text_clean _)))
  exact ⟨d,got⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.initial
#print axioms JsProof.JSCert.Source.UniqueGet.before_property
#print axioms JsProof.JSCert.Source.UniqueGet.before_access
#print axioms JsProof.JSCert.Source.UniqueGet.prior
#print axioms JsProof.JSCert.Source.UniqueGet.required

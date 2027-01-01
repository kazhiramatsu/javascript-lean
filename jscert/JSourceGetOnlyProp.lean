import JSourceGetOnlyOutput

/-! Characterize the complete default GetProperty call given a
    forced own answer. An absent property requires a null prototype.
    Later modules discharge the own-answer premise on both heaps. -/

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

structure UniqueGet.Known (st : E .t_state) (addr : T) (word : Text)
    (d : Option Descriptor) : Prop where
  safe : st.val.ok = true
  valid : addr.ok = true
  get : slot (getObj st.val addr) "object_get_" = atom "builtin_get_default"
  lookup : slot (getObj st.val addr) "object_get_prop_" = atom "builtin_get_prop_default"
  last : d = none → slot (getObj st.val addr) "object_proto_" = nullV
  own : ∀ {cfg : Input} {cx : E .t_execution_ctx} {q : GetRequest} {r : Getter},
    Execution.Derives cfg (.spec st cx q r) →
    q.val = .node "spec_object_get_own_prop" [addr,units word] →
    r.val = answer st.val (readDescriptor d)

theorem UniqueGet.ready (safe : st.val.ok = true) (d : Option Descriptor) :
    (answer st.val (readDescriptor d)).ok = true := by
  cases d <;> simp [answer,readDescriptor,T.ok,safe,atom]

theorem UniqueGet.end_chain (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_3" [addr,units word,nullV]) :
    r.val = answer st.val (readDescriptor none) := by
  cases at_spec_object_get_prop_3 run code (quiet rfl) with
  | red_spec_object_get_prop_3_null =>
    exact congrArg Subtype.val (DataGet.empty safe).1 |>.trans (DataGet.empty safe).2
  | red_spec_object_get_prop_3_not_null _ _ _ _ ptr _ _ =>
    exact False.elim (Forced.not_pointer (p:=ptr) (d:=.null) (triple (unwrap r838 code).2).2.2)

theorem UniqueGet.resolve (known : UniqueGet.Known st addr word d)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_2" [addr,units word,
      answer st.val (readDescriptor d)]) :
    r.val = answer st.val (readDescriptor d) := by
  cases at_spec_object_get_prop_2 run code (quiet rfl) with
  | red_spec_object_get_prop_2_not_undef =>
    exact (triple (unwrap r837 code).2).2.2
  | red_spec_object_get_prop_2_undef _ t _ ptr k parent _ guard next =>
    obtain ⟨locEq,keyEq,outEq⟩ := triple (unwrap r837 code).2
    obtain ⟨state,desc⟩ := Forced.returned (s:=t.val) (x:=F.full_descriptor_undef_0.val) outEq
    have same : t = st := Subtype.ext state
    subst t
    rw [missing_node] at desc
    cases d with
    | some => cases desc
    | none =>
      have edge : op {} "object_proto" [st.val,ptr.val,parent.val] = yes := guard
      rw [locEq] at edge
      have null := ((proto _ _ _).mp edge).2.trans (known.last rfl)
      apply UniqueGet.end_chain (addr:=addr) (word:=word) known.safe next
      change op {} "spec_object_get_prop_3" [ptr.val,k.val,parent.val] = _
      rw [locEq,keyEq,null]
      exact node_eq r838 (three_ok known.valid (text_clean _) (by simp [nullV,T.ok]))

theorem UniqueGet.lookup (known : UniqueGet.Known st addr word d)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_1"
      [atom "builtin_get_prop_default",addr,units word]) :
    r.val = answer st.val (readDescriptor d) := by
  cases at_spec_object_get_prop_1 run code (quiet rfl) with
  | red_spec_object_get_prop_1_default _ _ ptr k reply _ first next =>
    obtain ⟨_,locEq,keyEq⟩ := triple (unwrap r836 code).2
    have own := known.own first (by
      change op {} "spec_object_get_own_prop" [ptr.val,k.val] = _
      rw [locEq,keyEq]
      exact node_eq r832 (both_ok known.valid (text_clean _)))
    apply UniqueGet.resolve known next
    change op {} "spec_object_get_prop_2" [ptr.val,k.val,reply.val] = _
    rw [locEq,keyEq,own]
    exact node_eq r837 (three_ok known.valid (text_clean _) (UniqueGet.ready known.safe _))

theorem UniqueGet.property (known : UniqueGet.Known st addr word d)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop" [addr,units word]) :
    r.val = answer st.val (readDescriptor d) := by
  cases at_spec_object_get_prop run code (quiet rfl) with
  | red_spec_object_get_prop _ _ ptr k impl _ checked next =>
    obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r835 code).2
    have g : op {} "object_method"
        [F.object_get_prop__0.val,st.val,ptr.val,impl.val] = yes := checked
    have tag : F.object_get_prop__0.val = atom "object_get_prop_" :=
      node_eq (xs:=[]) r345 rfl
    rw [locEq,tag] at g
    have selected := ((method _ _ _ _).mp g).2.trans known.lookup
    apply UniqueGet.lookup known next
    change op {} "spec_object_get_prop_1" [impl.val,ptr.val,k.val] = _
    rw [selected,locEq,keyEq]
    exact node_eq r836 (three_ok (atom_clean _) known.valid (text_clean _))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.ready
#print axioms JsProof.JSCert.Source.UniqueGet.end_chain
#print axioms JsProof.JSCert.Source.UniqueGet.resolve
#print axioms JsProof.JSCert.Source.UniqueGet.lookup
#print axioms JsProof.JSCert.Source.UniqueGet.property

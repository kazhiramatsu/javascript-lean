import JSourceGetOnlyProp

/-! Recover mandatory method dispatch from the original object expression.
    Derivation and result equality coincide for each clean, known read
    with at least one independently constructed witness. -/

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

/-- The descriptor handed to Get may have been found on an ancestor.
Only the receiver's method and the complete GetProperty result are
needed to invert the remaining steps. -/
structure UniqueGet.Resolved (st : E .t_state) (addr : T) (word : Text)
    (d : Option Descriptor) : Prop where
  safe : st.val.ok = true
  valid : addr.ok = true
  get : slot (getObj st.val addr) "object_get_" = atom "builtin_get_default"
  property : ∀ {cfg : Input} {cx : E .t_execution_ctx} {q : GetRequest} {r : Getter},
    Execution.Derives cfg (.spec st cx q r) →
    q.val = .node "spec_object_get_prop" [addr,units word] →
    r.val = answer st.val (readDescriptor d)

theorem UniqueGet.Known.resolved (known : UniqueGet.Known st addr word d) :
    UniqueGet.Resolved st addr word d :=
  ⟨known.safe,known.valid,known.get,fun run code => UniqueGet.property known run code⟩

/-- Keep the actual child of GetProperty. Both data and accessor
continuations resume with this same receiver and reply. -/
theorem UniqueGet.tail_property (known : UniqueGet.Resolved st addr word d)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_1" [atom "builtin_get_default",x,addr,units word]) :
    ∃ rest : Expression, Execution.Derives cfg (.expr st cx rest out) ∧
      rest.val = .node "spec_object_get_2" [x,answer st.val (readDescriptor d)] := by
  cases at_spec_object_get_1 run code (quiet rfl) with
  | red_spec_object_get_1_default _ _ receiver ptr k reply _ first next =>
    obtain ⟨receiverEq,locEq,keyEq⟩ := triple (List.cons.inj (unwrap r829 code).2).2
    have got := known.property first (by
      change op {} "spec_object_get_prop" [ptr.val,k.val] = _
      rw [locEq,keyEq]
      exact node_eq r835 (both_ok known.valid (text_clean _)))
    refine ⟨_,next,?_⟩
    change op {} "spec_object_get_2" [receiver.val,reply.val] = _
    rw [receiverEq,got]
    have clean := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at clean
    have safe := clean.2.1
    exact node_eq r830 (both_ok (receiverEq ▸ safe) (UniqueGet.ready known.safe _))
  | red_spec_object_get_args_obj =>
    have eq := (List.cons.inj (unwrap r829 code).2).1
    exact False.elim ((by decide : ("builtin_get_args_obj" : String) ≠ "builtin_get_default")
      (unwrap r128 eq).1)
  | red_spec_object_get_1_function =>
    have eq := (List.cons.inj (unwrap r829 code).2).1
    exact False.elim ((by decide : ("builtin_get_function" : String) ≠ "builtin_get_default")
      (unwrap r130 eq).1)

theorem UniqueGet.tail_receiver (known : UniqueGet.Resolved st addr word d)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get" [addr,units word]) :
    ∃ rest : Expression, Execution.Derives cfg (.expr st cx rest out) ∧
      rest.val = .node "spec_object_get_2" [Concrete.asVal addr,answer st.val (readDescriptor d)] := by
  cases at_spec_object_get run code (quiet rfl) with
  | red_spec_object_get _ _ ptr k impl _ checked next =>
    obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r828 code).2
    have g : op {} "object_method" [F.object_get__0.val,st.val,ptr.val,impl.val] = yes := checked
    have tag : F.object_get__0.val = atom "object_get_" := node_eq (xs:=[]) r342 rfl
    rw [locEq,tag] at g
    have selected := ((method _ _ _ _).mp g).2.trans known.get
    apply UniqueGet.tail_property (x:=Concrete.asVal addr) known next
    change op {} "spec_object_get_1" [impl.val,op {} "value_object" [ptr.val],ptr.val,k.val] = _
    rw [selected,locEq,keyEq,ptr_node known.valid]
    have safe : (Concrete.asVal addr).ok = true := by
      have h := known.valid
      cases addr <;> first | exact h | simp [Concrete.asVal,T.ok,num]
    exact node_eq r829 (by simp [atom_clean,safe,known.valid,text_clean])

theorem UniqueGet.via_property (known : UniqueGet.Resolved st addr word d)
    (yields : UniqueGet.Yields d v)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_1" [atom "builtin_get_default",x,addr,units word]) :
    out.val = normalOut st.val (.val v) := by
  obtain ⟨_,next,reply⟩ := UniqueGet.tail_property known run code
  exact UniqueGet.finish known.safe yields next reply

theorem UniqueGet.via_receiver (known : UniqueGet.Resolved st addr word d)
    (yields : UniqueGet.Yields d v)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get" [addr,units word]) :
    out.val = normalOut st.val (.val v) := by
  obtain ⟨_,next,reply⟩ := UniqueGet.tail_receiver known run code
  exact UniqueGet.finish known.safe yields next reply

theorem UniqueGet.access (known : UniqueGet.Known st addr word d)
    (yields : UniqueGet.Yields d v)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_1" [atom "builtin_get_default",x,addr,units word]) :
    out.val = normalOut st.val (.val v) :=
  UniqueGet.via_property known.resolved yields run code

theorem UniqueGet.request (known : UniqueGet.Known st addr word d)
    (yields : UniqueGet.Yields d v)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get" [addr,units word]) :
    out.val = normalOut st.val (.val v) :=
  UniqueGet.via_receiver known.resolved yields run code

structure UniqueGet.Exact (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (d : Option Descriptor) (v : Objects.Value) : Prop where
  witness : DataGet.Read cfg st cx l word d v
  iff : ∀ {key : E .t_string} {out : E .t_out}, key.val = units word →
    (Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut st.val (.val v))

theorem UniqueGet.exact (known : UniqueGet.Known st l.val word d)
    (yields : UniqueGet.Yields d v) (witness : DataGet.Read cfg st cx l word d v) :
    UniqueGet.Exact cfg st cx l word d v := by
  refine ⟨witness,?_⟩
  intro key out name
  constructor
  · intro run
    apply UniqueGet.request known yields run
    change op {} "spec_object_get" [l.val,key.val] = _
    rw [name]
    exact node_eq r828 (both_ok known.valid (text_clean _))
  · intro right
    obtain ⟨k,r,u,raw,_,_,got,_,seen⟩ := witness
    have ks : k = key := Subtype.ext (raw.trans name.symm)
    have us : u = out := Subtype.ext (seen.trans right.symm)
    subst u k
    exact got.execution

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.Known.resolved
#print axioms JsProof.JSCert.Source.UniqueGet.tail_property
#print axioms JsProof.JSCert.Source.UniqueGet.tail_receiver
#print axioms JsProof.JSCert.Source.UniqueGet.via_property
#print axioms JsProof.JSCert.Source.UniqueGet.via_receiver
#print axioms JsProof.JSCert.Source.UniqueGet.access
#print axioms JsProof.JSCert.Source.UniqueGet.request
#print axioms JsProof.JSCert.Source.UniqueGet.exact

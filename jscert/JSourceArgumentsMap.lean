import JSourceArgumentsSweep

/-! Construct a separate map object at the fresh address. The strict run performs no aliasing writes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

variable {mapPtr : E .t_object_loc} {sub : E (.seq .t_string)}
  {given : E (.seq .t_value)} {chain : E (.seq .t_env_loc)}

theorem ArgObject.Layout.present (h : ArgObject.Layout st n o) :
    Bound (st.val.atN 0) (ArgObject.addr n) := by
  apply (h.state.domain _).mp
  change IsObj (getObj st.val (pointer n).val)
  rw [h.heap.found]
  exact ⟨_,_,_,rfl,text_clean _,Catch.nil_ok⟩

theorem ArgObject.Layout.mapping (h : ArgObject.Layout st n o) (p : WithStmt.Prepared st.val j) :
    n ≠ j ∧ ArgObject.Layout p.store n o ∧ Immutable.Keeps st p.store := by
  have stay := ((object_frame p.alloc WithStmt.shape).objects _ h.present).2
  have env := (p.alloc.object_alloc WithStmt.shape).2.2.2.2
  refine ⟨fun eq => p.alloc.future_object (Nat.le_of_eq eq.symm) h.present,
    ⟨p.final,⟨p.final.clean,?_,pointer_clean _,stay.trans h.heap.found,h.heap.valid⟩,
      h.extensible,p.later.accessor _ h.thrower⟩,p.final,p.later,env⟩
  obtain ⟨m,e,layout⟩ := (p.alloc.object_step WithStmt.shape).layout
  change 0 < (insertObject st.val j WithStmt.shape).args.length
  rw [layout]
  exact Nat.zero_lt_succ _

def ArgObject.mapping (n : Nat) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) :=
  T.node "spec_arguments_object_map"
    [ArgObject.addr n,names.val,args.val,scope.val,yes]

def ArgObject.beginMap (n j : Nat) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) (s : T) :=
  T.node "spec_arguments_object_map_1"
    [ArgObject.addr n,names.val,args.val,scope.val,yes,normalOut s (ArgObject.addr j)]

theorem ArgObject.Inputs.mapping_eq (h : ArgObject.Inputs names args scope)
    (p : ptr.val = ArgObject.addr n) (strict : bit.val = yes) :
    (F.spec_arguments_object_map_5 ptr names args scope bit).val =
      ArgObject.mapping n names args scope := by
  change op {} "spec_arguments_object_map" [ptr.val,names.val,args.val,scope.val,bit.val] = _
  rw [p,strict]
  exact node_eq r503 (Catch.five_ok (pointer_clean _) h.formal h.actual h.environment yes_clean)

theorem ArgObject.Inputs.start_eq (h : ArgObject.Inputs names args scope)
    (p : ptr.val = ArgObject.addr n) (strict : bit.val = yes)
    (alloc : WithStmt.Prepared st.val j) :
    (F.spec_arguments_object_map_1_6 ptr names args scope bit alloc.out).val =
      ArgObject.beginMap n j names args scope alloc.store.val := by
  change op {} "spec_arguments_object_map_1"
    [ptr.val,names.val,args.val,scope.val,bit.val,alloc.out.val] = _
  rw [p,strict,alloc.out_eq]
  apply node_eq r504
  simp only [List.all_cons,List.all_nil]
  rw [show (ArgObject.addr n).ok = true from pointer_clean n,
    normal_ok alloc.final alloc.value,h.formal,h.actual,h.environment,yes_clean]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Layout.present
#print axioms JsProof.JSCert.Source.ArgObject.Layout.mapping
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.mapping_eq
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.start_eq

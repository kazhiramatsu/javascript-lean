import JSourceArgumentsStop

/-! For a strict function, both in-range and extra actual arguments advance without creating an alias. -/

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

def ArgObject.resume (n j i : Nat) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) (s : T) :=
  T.node "spec_arguments_object_map_3"
    [ArgObject.addr n,names.val,args.val,scope.val,yes,ArgObject.addr j,nilV,.z i,normalOut s yes]

theorem ArgObject.element_ok (ok : x.ok = true) (hit : x.args[i]? = some y) :
    y.ok = true := by
  have all : x.args.all T.ok = true := by
    cases x <;> simp_all only [T.ok,T.args,List.all_nil]
  exact List.all_eq_true.mp all _ (List.mem_of_getElem? hit)

theorem ArgObject.Inputs.resume_eq (h : ArgObject.Inputs names args scope)
    (p : ptr.val = ArgObject.addr n) (m : mapPtr.val = ArgObject.addr j)
    (strict : bit.val = yes) (empty : aliases.val = nilV)
    (pos : cursor.val = .z i) (state : StateOK st.val)
    (ret : result.val = normalOut st.val yes) :
    (F.spec_arguments_object_map_3_9 ptr names args scope bit mapPtr aliases cursor result).val =
      ArgObject.resume n j i names args scope st.val := by
  change op {} "spec_arguments_object_map_3"
    [ptr.val,names.val,args.val,scope.val,bit.val,mapPtr.val,aliases.val,cursor.val,result.val] = _
  rw [p,strict,m,empty,pos,ret]
  apply node_eq r506
  simp only [List.all_cons,List.all_nil]
  rw [show (ArgObject.addr n).ok = true from pointer_clean n,
    show (ArgObject.addr j).ok = true from pointer_clean j,show (T.z i).ok = true by simp [T.ok],
    show (normalOut st.val yes).ok = true from normal_ok state (.primitive (.boolean true)),
    h.formal,h.actual,h.environment,yes_clean,Catch.nil_ok]
  rfl

theorem ArgObject.Inputs.advance (h : ArgObject.Inputs names args scope)
    (next : Execution.Derives cfg (.expr st cx
      (F.spec_arguments_object_map_2_8 (pointer n) names args scope F.true_0 (pointer j)
        F.nil_0 (F.sym43 (ByteIndex.integer i) F.sym45)) out)) :
    Execution.Derives cfg (.expr post cx
      (F.spec_arguments_object_map_3_9 (pointer n) names args scope F.true_0 (pointer j)
        F.nil_0 (ByteIndex.integer i) (F.out_ter_2 st F.true_0)) out) := by
  by_cases within : i < names.val.args.length
  · obtain ⟨x,found⟩ := h.member i within
    have chosen : holds (F.ZNth_3 (ByteIndex.integer i) names x) :=
      (ArgObject.selection (i:=i) rfl).mpr ⟨h.formal,ArgObject.element_ok h.formal found,found⟩
    exact .red_spec_arguments_object_map_3_cont_next x post cx (pointer n) names args scope
      F.true_0 (pointer j) F.nil_0 (ByteIndex.integer i) st F.true_0 out chosen (.inl rfl) next
  · exact .red_spec_arguments_object_map_3_next post cx (pointer n) names args scope
      F.true_0 (pointer j) F.nil_0 (ByteIndex.integer i) st F.true_0 out
      (ArgObject.past (i:=i) rfl h.formal (Nat.le_of_not_lt within)) next

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.element_ok
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.resume_eq
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.advance

import JSourceArgumentsCursor

/-! The negative cursor cannot select a value or install an alias when the map is empty. -/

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

def ArgObject.loop (n j count : Nat) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) :=
  T.node "spec_arguments_object_map_2"
    [ArgObject.addr n,names.val,args.val,scope.val,yes,ArgObject.addr j,nilV,ArgObject.index count]

theorem ArgObject.Inputs.seek (h : ArgObject.Inputs names args scope)
    (p : ptr.val = ArgObject.addr n) (m : mapPtr.val = ArgObject.addr j)
    (strict : bit.val = yes) (empty : aliases.val = nilV)
    (pos : cursor.val = ArgObject.index count) :
    (F.spec_arguments_object_map_2_8 ptr names args scope bit mapPtr aliases cursor).val =
      ArgObject.loop n j count names args scope := by
  change op {} "spec_arguments_object_map_2"
    [ptr.val,names.val,args.val,scope.val,bit.val,mapPtr.val,aliases.val,cursor.val] = _
  rw [p,strict,m,empty,pos]
  apply node_eq r505
  simp only [List.all_cons,List.all_nil]
  rw [show (ArgObject.addr n).ok = true from pointer_clean n,
    show (ArgObject.addr j).ok = true from pointer_clean j,ArgObject.index_ok,
    h.formal,h.actual,h.environment,yes_clean,Catch.nil_ok]
  rfl

theorem ArgObject.end_eq (p : ptr.val = ArgObject.addr n) (m : mapPtr.val = ArgObject.addr j)
    (empty : aliases.val = nilV) :
    (F.spec_arguments_object_map_8_3 ptr mapPtr aliases).val =
      .node "spec_arguments_object_map_8" [ArgObject.addr n,ArgObject.addr j,nilV] := by
  change op {} "spec_arguments_object_map_8" [ptr.val,mapPtr.val,aliases.val] = _
  rw [p,m,empty]
  exact node_eq r511 (three_ok (pointer_clean _) (pointer_clean _) Catch.nil_ok)

theorem ArgObject.no_aliases (state : StateOK st.val) :
    Response cfg st cx (.node "spec_arguments_object_map_8"
      [ArgObject.addr n,ArgObject.addr j,nilV]) (normalOut st.val emptyRV) := by
  have code := ArgObject.end_eq (n:=n) (j:=j) (ptr:=pointer n) (mapPtr:=pointer j)
    rfl rfl (WithStmt.nil_eq .t_string)
  have reply : (F.out_void_1 st).val = normalOut st.val emptyRV := Catch.void_eq state
  refine ⟨⟨_,_,code,reply,.red_spec_arguments_object_map_8_nil st cx (pointer n) (pointer j)⟩,?_⟩
  intro e out run input
  cases at_spec_arguments_object_map_8 run input (quiet rfl) with
  | red_spec_arguments_object_map_8_nil => exact reply
  | red_spec_arguments_object_map_8_cons _ _ _ _ _ _ xs _ ne =>
    have eq : xs = F.nil_0 :=
      Subtype.ext ((triple (unwrap r511 input).2).2.2.trans (WithStmt.nil_eq .t_string).symm)
    exact False.elim (ne eq)

theorem ArgObject.Inputs.stop (h : ArgObject.Inputs names args scope)
    (state : StateOK st.val) :
    Response cfg st cx (ArgObject.loop n j 0 names args scope)
      (normalOut st.val emptyRV) := by
  let k := asInteger (-1)
  have hk : k.val = ArgObject.index 0 := rfl
  have code := h.seek (n:=n) (j:=j) (ptr:=pointer n) (mapPtr:=pointer j)
    rfl rfl true_bit (WithStmt.nil_eq .t_string) hk
  have guard := (ArgObject.negative hk).mpr rfl
  have done := ArgObject.no_aliases (cfg:=cfg) (cx:=cx) (n:=n) (j:=j) state
  have reply : (F.out_void_1 st).val = normalOut st.val emptyRV := Catch.void_eq state
  refine ⟨⟨_,_,code,reply,.red_spec_arguments_object_map_2_negative st cx (pointer n)
    names args scope F.true_0 (pointer j) F.nil_0 k _ guard
      (.red_spec_arguments_object_map_8_nil _ _ _ _)⟩,?_⟩
  intro e out run input
  cases at_spec_arguments_object_map_2 run input (quiet rfl) with
  | red_spec_arguments_object_map_2_negative _ _ p _ _ _ _ m aliases _ _ _ child =>
    obtain ⟨a,_,_,_,_,b,nil,_⟩ := eight (unwrap r505 input).2
    exact done.force child (ArgObject.end_eq a b nil)
  | red_spec_arguments_object_map_2_positive _ _ _ _ _ _ _ _ _ _ _ cursor _ _ test =>
    obtain ⟨_,_,_,_,_,_,_,pos⟩ := eight (unwrap r505 input).2
    exact False.elim (ArgObject.none_left (cursor:=cursor) pos test)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.seek
#print axioms JsProof.JSCert.Source.ArgObject.end_eq
#print axioms JsProof.JSCert.Source.ArgObject.no_aliases
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.stop

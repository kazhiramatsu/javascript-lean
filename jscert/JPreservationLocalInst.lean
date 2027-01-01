import JPreservationLocalResolve
import JPreservationGlobalDecl

/-!
Declaration Binding Instantiation (JsPrettyRules.v 2758–2778,
JsInterpreter.v 1293–1302, JsCorrectness.v 2843–2858). Every name
is looked up in order. An existing binding is untouched. Otherwise
CreateMutableBinding and SetMutableBinding(undefined) run in order.
The strictness and deletability bits are separate.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

def varRequest (l : T) (xs : List T) (free strict : Bool) :=
  T.node "spec_binding_inst_var_decls" [l,ls xs,flag free,flag strict]

def seed (l k : T) (free strict : Bool) :=
  T.node "spec_env_record_create_set_mutable_binding"
    [l,k,Concrete.present (flag free),Concrete.undef,flag strict]

structure Prepare (cfg : Input) (st : St) (cx : Ctx)
    (l k : T) (free strict bit : Bool) (next : St) : Prop where
  place : Place st.val l k
  checked : Asked cfg st cx l k bit
  preserve : bit = true → st = next
  create : bit = false → Response cfg st cx (seed l k free strict)
    (normalOut next.val emptyRV)
  final : StateOK next.val
  frame : Later st.val next.val

theorem Record.exists_already (h : Record st.val l d) (key : Name k) (hit : getKey d k ≠ absent) :
    Prepare cfg st cx l k free strict true st := by
  have check := h.test (cfg := cfg) (cx := cx) key
  rw [bne,Bool.eq_false_iff.mpr (fun same => hit ((T.beq_iff _ _).mp same))] at check
  exact ⟨⟨h.state,h.live,key⟩,check,fun _ => rfl,(by intro e; cases e),h.state,.refl _⟩

theorem Record.fresh (h : Record st.val l d) (key : Name k) (miss : getKey d k = absent) :
    Prepare cfg st cx l k free strict false (h.next key free) :=
  ⟨⟨h.state,h.live,key⟩,h.skipped key miss,(by intro e; cases e),
    fun _ => h.initialize key free strict miss (.primitive .undef),
    (h.newCell key free).state,(h.edited k (mode free) Concrete.undef).later⟩

structure Hoisted (cfg : Input) (st : St) (cx : Ctx) (l : T)
    (xs : List T) (free strict : Bool) (post : St) : Prop where
  state : StateOK st.val
  keys : Source (.seq .t_string) (ls xs)
  typed : Has (.seq .t_string) (ls xs)
  live : Bound (st.val.atN 1) l
  final : StateOK post.val
  frame : Later st.val post.val
  proof : Response cfg st cx (varRequest l xs free strict) (normalOut post.val emptyRV)

theorem Hoisted.nil (hs : StateOK st.val) (bound : Bound (st.val.atN 1) l) :
    Hoisted cfg st cx l [] free strict st := by
  have ty : Has .t_env_loc l := by
    obtain ⟨i,rfl⟩ := hs.env_index bound
    exact .envId i
  have ts : Has (.seq .t_string) (ls []) := has_op (.group4 .nil_0) .nil (compute_eq r321 rfl rfl)
  refine ⟨hs,.nil,ts,bound,hs,.refl _,⟨⟨F.spec_binding_inst_var_decls_4 ⟨l,ty⟩ F.nil_0
    (Branch.bit free) (Branch.bit strict),F.out_void_1 st,?_,Catch.void_eq hs,
    .red_spec_binding_inst_var_decls_nil _ _ _ _ _⟩,
      fun run code => variables_empty hs run code⟩⟩
  change op {} _ [l,(@F.nil_0 .t_string).val,flag free,flag strict] = _
  rw [nil_eq]
  exact node_eq r537 (Catch.four_ok (hs.env_clean bound) Catch.nil_ok
    (Branch.boolean_clean _) (Branch.boolean_clean _))

def Hoisted.names (h : Hoisted cfg st cx l xs free strict post) : E (.seq .t_string) :=
  ⟨ls xs,h.typed⟩

theorem Hoisted.run (h : Hoisted cfg st cx l xs free strict post) (ptr : env.val = l) :
    Execution.Derives cfg (.expr st cx
      (F.spec_binding_inst_var_decls_4 env h.names (Branch.bit free) (Branch.bit strict))
      (F.out_void_1 post)) := by
  apply (h.proof.iff ?_).mpr (Catch.void_eq h.final)
  change op {} _ [env.val,ls xs,flag free,flag strict] = _
  rw [ptr]
  exact node_eq r537 (Catch.four_ok (h.state.env_clean h.live) h.keys.clean
    (Branch.boolean_clean _) (Branch.boolean_clean _))

theorem seed_eq {k : E .t_string} {a b : E .t_bool}
    (key : Name k.val) (live : env.val.ok = true)
    (config : a.val = flag free) (mode : b.val = flag strict) :
    (F.spec_env_record_create_set_mutable_binding_5 env k (F.Some_1 a) F.undef_0 b).val =
      seed env.val k.val free strict := by
  change op {} _ [env.val,k.val,op {} "Some" [a.val],(F.value_prim_1 F.undef_0).val,b.val] = _
  rw [config,mode,Catch.undefined_value,node_eq r70 (single_ok (Branch.boolean_clean free))]
  exact node_eq r699 (Catch.five_ok live key.clean (option_clean free)
    Catch.undef_clean (Branch.boolean_clean strict))

end JsProof.JSCert.Typed.Invariant.Local

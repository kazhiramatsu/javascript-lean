import JPreservationLocalWrite
import JPreservationWithChoice

/-!
CreateMutableBinding with a concrete deletability flag. Strict eval
uses a fresh declarative record with the flag set. Ordinary variable
environments also use this rule with the flag cleared.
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

def made (s l d k : T) (free : Bool) :=
  storeValue s l d k free Concrete.undef

def seeded (d k : T) (free : Bool) := table d k free Concrete.undef

theorem option_eq (b : Bool) : (F.Some_1 (Branch.bit b)).val = present (flag b) :=
  node_eq r70 (single_ok (Primitive.clean (.boolean _)))

theorem option_clean (b : Bool) : (present (flag b)).ok = true := by
  rw [present,T.ok]
  exact single_ok (Primitive.clean (.boolean _))

theorem assigned (b : Bool) : op {} "unsome_default" [no,present (flag b)] = flag b := by
  apply compute_eq r1013 (both_ok (Primitive.clean (.boolean false)) (option_clean _))
  cases b <;> rfl

theorem Record.newCell (h : Record s l d) (key : Name k) (free : Bool) :
    Cell (made s l d k free) l (seeded d k free) k free Concrete.undef :=
  h.install key free (.primitive .undef)

def Record.next (h : Record st.val l d) (key : Name k) (free : Bool) : St :=
  ⟨made st.val l d k free,h.write_typed st.property key (mode_typed free)
    (mode_valid free) (.primitive .undef)⟩

theorem Record.create_only (h : Record st.val l d) (key : Name k)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_mutable_binding_1" [l,k,flag free,envDecl d]) :
    getKey d k = absent ∧ out.val = normalOut (made st.val l d k free) emptyRV := by
  cases at_spec_env_record_create_mutable_binding_1 run input (quiet rfl) with
  | red_spec_env_record_create_mutable_binding_1_object =>
    exact False.elim (Catch.decl_ne_object (Catch.quad (unwrap r696 input).2).2.2.2)
  | red_spec_env_record_create_mutable_binding_1_decl_indom _ _ env name b recd state fresh written =>
    obtain ⟨addr,keyEq,bitEq,entry⟩ := Catch.quad (unwrap r696 input).2
    change ¬op {} "decl_env_record_indom" [recd.val,name.val] = yes at fresh
    rw [Catch.decl_same entry,keyEq,h.contains key] at fresh
    have value := congrArg Subtype.val written
    change state.val = op {} "env_record_write_decl_env"
      [st.val,env.val,name.val,op {} "mutability_of_bool" [b.val],(F.value_prim_1 F.undef_0).val] at value
    rw [addr,keyEq,bitEq,mode_eq,WithStmt.undef_value,
      h.write_eq key (mode_valid free) (.primitive .undef)] at value
    exact ⟨Classical.byContradiction fresh,
      (congrArg (fun z => op {} "out_void" [z]) value).trans
        (Catch.void_eq (h.newCell key free).state)⟩

theorem Record.created (h : Record st.val l d) (key : Name k) (free : Bool)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_mutable_binding" [l,k,Concrete.present (flag free)]) :
    getKey d k = absent ∧ out.val = normalOut (made st.val l d k free) emptyRV := by
  cases at_spec_env_record_create_mutable_binding run input (quiet rfl) with
  | red_spec_env_record_create_mutable_binding _ _ env name opt b _ recd selected test child =>
    obtain ⟨whereEq,keyEq,optEq⟩ := triple (unwrap r695 input).2
    have flagEq := congrArg Subtype.val selected
    change b.val = op {} "unsome_default" [F.false_0.val,opt.val] at flagEq
    rw [Script.Global.false_bit,optEq,assigned] at flagEq
    have lookup := Catch.read_env test
    rw [whereEq,h.hit] at lookup
    apply h.create_only key child
    change op {} _ [env.val,name.val,b.val,recd.val] = _
    rw [whereEq,keyEq,flagEq,lookup]
    exact node_eq r696 (Catch.four_ok (h.state.env_clean h.live) key.clean
      (Primitive.clean (.boolean _)) (Catch.decl_clean h.bindings.valid.1))

theorem Record.create (h : Record st.val l d) (key : Name k) (free : Bool)
    (fresh : getKey d k = absent) :
    Response cfg st cx (.node "spec_env_record_create_mutable_binding" [l,k,Concrete.present (flag free)])
      (normalOut (made st.val l d k free) emptyRV) := by
  refine ⟨?_,fun run code => (h.created key free run code).2⟩
  let name : E .t_string := ⟨k,key.typed⟩
  let b := Branch.bit free
  refine ⟨F.spec_env_record_create_mutable_binding_3 h.whereAt name (F.Some_1 b),
    F.out_void_1 (h.next key free),?_,Catch.void_eq (h.newCell key free).state,
    .red_spec_env_record_create_mutable_binding _ _ _ _ _ b _ _ ?_ h.presence
      (.red_spec_env_record_create_mutable_binding_1_decl_indom _ _ _ _ _ _ _ ?_ ?_)⟩
  · change op {} _ [l,k,(F.Some_1 (Branch.bit free)).val] = _
    rw [option_eq]
    exact node_eq r695 (three_ok (h.state.env_clean h.live) key.clean (option_clean free))
  · apply Subtype.ext
    change flag free = op {} "unsome_default" [F.false_0.val,(F.Some_1 (Branch.bit free)).val]
    rw [Script.Global.false_bit,option_eq,assigned]
  · exact fun member => (h.contains key).mp member fresh
  · apply Subtype.ext
    change made st.val l d k free = op {} "env_record_write_decl_env"
      [st.val,l,k,op {} "mutability_of_bool" [flag free],(F.value_prim_1 F.undef_0).val]
    rw [mode_eq,WithStmt.undef_value]
    exact (h.write_eq key (mode_valid free) (.primitive .undef)).symm

end JsProof.JSCert.Typed.Invariant.Local

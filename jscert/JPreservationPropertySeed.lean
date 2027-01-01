import JPreservationPropertyCreate
import JPreservationLocalVariables

/-!
CreateSetMutableBinding follows the creation by SetMutableBinding
with undefined. At an ordinary receiver that second write is a
SameValue hit. Both steps are required, even though the state does
not change in the second one.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Local (at_spec_env_record_create_mutable_binding at_spec_env_record_create_mutable_binding_1
  at_spec_env_record_create_set_mutable_binding at_spec_env_record_create_set_mutable_binding_1)

open Local (Prepare)

theorem Ordinary.after (h : Ordinary obj c m) (word : Values.Text) (d : Descriptor) :
    Ordinary (obj.put (.string word) d) c m :=
  ⟨h.lookup,h.can,h.put,h.define⟩

theorem after_blank (h : BoundTo st l (units word) addr provide)
    (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (ordinary : Ordinary obj c m) (strict : Bool) :
    let store := heap.put valid blank
    Response cfg store cx (.node "spec_env_record_set_mutable_binding"
      [l,units word,Concrete.undef,flag strict]) (normalOut store.val emptyRV) := by
  intro store
  have frame : Frame st store addr word := .data heap valid h.place.state
    (item := .undef) (.primitive .undef)
  have old : (obj.put (.string word) blank).own (.string word) =
      some (.data .undef true true true) := obj.own_put _ _
  have value : Value store.val (.val .undef) := .primitive .undef
  have change := (ordinary.after word blank).observe (cfg := cfg) (cx := cx)
    (b := Branch.bit strict) (val := ⟨_,value.typed⟩) (heap.afterPut valid blank)
    valid frame.state old (Branch.boolean_clean _) rfl value
  rw [edited,ite_eq_left rfl] at change
  exact (h.after frame).set value change

theorem seed_tail (h : BoundTo st l k addr provide)
    (write : Response cfg st cx (.node "spec_env_record_set_mutable_binding"
      [l,k,Concrete.undef,flag strict]) (normalOut st.val emptyRV))
    (run : Execution.Derives cfg (.expr post cx e out))
    (input : e.val = .node "spec_env_record_create_set_mutable_binding_1"
      [normalOut st.val emptyRV,l,k,Concrete.undef,flag strict]) :
    out.val = normalOut st.val emptyRV := by
  cases at_spec_env_record_create_set_mutable_binding_1 run input
      (quiet_normal rfl h.place.state .empty) with
  | red_spec_env_record_create_set_mutable_binding_1 next _ _ env name item bit _ child =>
    obtain ⟨start,eqEnv,eqName,eqItem,eqBit⟩ := Catch.quint (unwrap r700 input).2
    have same : next = st := Subtype.ext (Catch.void_input start)
    subst next
    apply write.force child
    change op {} _ [env.val,name.val,item.val,bit.val] = _
    rw [eqEnv,eqName,eqItem,eqBit]
    exact node_eq r711 (Catch.four_ok h.place.live_key h.place.name.clean Catch.undef_clean
      (Branch.boolean_clean _))

theorem BoundTo.seed (h : BoundTo st l key.val addr provide)
    (opening : Opening cfg st cx addr key post) (frame : Frame st post addr word)
    (write : Response cfg post cx (.node "spec_env_record_set_mutable_binding"
      [l,key.val,Concrete.undef,flag strict]) (normalOut post.val emptyRV)) :
    Response cfg st cx (Local.seed l key.val true strict) (normalOut post.val emptyRV) := by
  have bit := Branch.boolean_clean strict
  have live := h.place.live_key
  have name := h.place.name.clean
  constructor
  · let item : E .t_value := ⟨Concrete.undef,Value.typed (s := st.val) (.primitive .undef)⟩
    let opt := F.Some_1 (Branch.bit true)
    let final := F.out_void_1 post
    have make : (F.spec_env_record_create_mutable_binding_3 h.place.ptr key opt).val =
        .node "spec_env_record_create_mutable_binding" [l,key.val,present yes] := by
      change op {} _ [l,key.val,(F.Some_1 (Branch.bit true)).val] = _
      rw [Local.option_eq]
      exact node_eq r695 (three_ok live name (Local.option_clean _))
    refine ⟨F.spec_env_record_create_set_mutable_binding_5 h.place.ptr key opt item
      (Branch.bit strict),final,?_,Catch.void_eq frame.state,
      .red_spec_env_record_create_set_mutable_binding _ _ _ _ _ _ _ _ final
        (((h.create opening).iff make).mpr (Catch.void_eq frame.state))
        (.red_spec_env_record_create_set_mutable_binding_1 _ _ _ _ _ _ _ _ ?_)⟩
    · change op {} _ [l,key.val,(F.Some_1 (Branch.bit true)).val,Concrete.undef,flag strict] = _
      rw [Local.option_eq]
      exact node_eq r699 (Catch.five_ok live name (Local.option_clean _) Catch.undef_clean bit)
    · exact (write.iff (node_eq r711 (Catch.four_ok live name Catch.undef_clean bit))).mpr
        (Catch.void_eq frame.state)
  · intro term o run input
    cases at_spec_env_record_create_set_mutable_binding run input (quiet rfl) with
    | red_spec_env_record_create_set_mutable_binding _ _ env k opt val b _ start make next =>
      obtain ⟨eqEnv,eqName,eqOpt,eqVal,eqBit⟩ := Catch.quint (unwrap r699 input).2
      have mid := (h.create opening).force make (by
        change op {} _ [env.val,k.val,opt.val] = _
        rw [eqEnv,eqName,eqOpt]
        exact node_eq r695 (three_ok live name (Local.option_clean true)))
      apply seed_tail (h.after frame) write next
      change op {} _ [start.val,env.val,k.val,val.val,b.val] = _
      rw [eqEnv,eqName,eqVal,eqBit,mid]
      exact node_eq r700 (Catch.five_ok (Outcome.clean (.terminated frame.state (.normal .empty)))
        live name Catch.undef_clean bit)

theorem BoundTo.install (h : BoundTo st l (units word) addr provide)
    (heap : HeapReplay.Ready st addr obj c m) (valid : Values.Text.Valid word)
    (chain : Script.Global.ChainMiss st.val word addr.val) (has : Script.Global.OrdinaryHas st.val addr.val)
    (ordinary : Ordinary obj c m) (extensible : obj.extensible = true) :
    Prepare cfg st cx l (units word) true strict false (heap.put valid blank) := by
  have opening := Opening.ordinary (cfg := cfg) (cx := cx) heap valid h.place.state chain has ordinary extensible
  have frame : Frame st (heap.put valid blank) addr word :=
    .data heap valid h.place.state (item := .undef) (.primitive .undef)
  exact ⟨h.place,h.ask opening.missing,(by intro bad; cases bad),
    fun _ => h.seed opening frame (after_blank h heap valid ordinary strict),
    frame.state,frame.later⟩

end JsProof.JSCert.Typed.Invariant.Property

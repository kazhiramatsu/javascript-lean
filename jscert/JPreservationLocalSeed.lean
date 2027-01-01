import JPreservationLocalCreate

/-!
JsPrettyRules.v 2545–2553 and 2770–2778. The create/set auxiliary
performs two distinct writes, including for an undefined initializer.
Neither write allocates a second record.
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

theorem collapse (s l d k : T) (b : Bool) (v : T) (h : StateOK s) :
    storeValue (made s l d k b) l (seeded d k b) k b v = storeValue s l d k b v := by
  obtain ⟨_,a⟩ := h.allocation
  obtain ⟨m,e,rfl⟩ := a.layout
  change frame m (putKey (putKey e l _) l (envDecl (table (seeded d k b) k b v))) _ = _
  rw [Catch.put_twice,seeded,table,table,Catch.put_twice]
  rfl

def Record.installed (h : Record st.val l d) (key : Name k) (free : Bool)
    (value : Value st.val v) : St :=
  ⟨storeValue st.val l d k free v,h.write_typed st.property key
    (mode_typed free) (mode_valid free) value⟩

theorem Record.rewrite (h : Record st.val l d) (key : Name k)
    (free strict : Bool) (value : Value st.val v) :
    Response cfg (h.next key free) cx (.node "spec_env_record_set_mutable_binding" [l,k,v,flag strict])
      (normalOut (storeValue st.val l d k free v) emptyRV) := by
  have store : Cell (h.next key free).val l (seeded d k free) k free Concrete.undef :=
    h.newCell key _
  have next := value.later (h.edited k (mode free) Concrete.undef).later
  rw [← collapse st.val l d k free v h.state]
  exact store.assign strict next

theorem Record.seed_tail (h : Record st.val l d) (key : Name k) (value : Value st.val v)
    (run : Execution.Derives cfg (.expr st cx e out))
    (input : e.val = .node "spec_env_record_create_set_mutable_binding_1"
      [normalOut (made st.val l d k free) emptyRV,l,k,v,flag strict]) :
    out.val = normalOut (storeValue st.val l d k free v) emptyRV := by
  cases at_spec_env_record_create_set_mutable_binding_1 run input
      (quiet_normal rfl (h.newCell key free).state .empty) with
  | red_spec_env_record_create_set_mutable_binding_1 post _ _ env name val bit _ next =>
    obtain ⟨start,addr,keyEq,valueEq,bitEq⟩ := Catch.quint (unwrap r700 input).2
    have store : post = h.next key free := Subtype.ext (Catch.void_input start)
    rw [store] at next
    apply (h.rewrite key free strict value).force next
    change op {} _ [env.val,name.val,val.val,bit.val] = _
    rw [addr,keyEq,valueEq,bitEq]
    exact node_eq r711 (Catch.four_ok (h.state.env_clean h.live) key.clean value.clean
      (Primitive.clean (.boolean _)))

theorem Record.initialize (h : Record st.val l d) (key : Name k) (free strict : Bool)
    (fresh : getKey d k = absent) (value : Value st.val v) :
    Response cfg st cx (.node "spec_env_record_create_set_mutable_binding"
      [l,k,Concrete.present (flag free),v,flag strict])
      (normalOut (storeValue st.val l d k free v) emptyRV) := by
  have bit := Primitive.clean (.boolean strict)
  have live := h.state.env_clean h.live
  have init := h.newCell key free
  have result := (h.install key free value).state
  constructor
  · let name : E .t_string := ⟨k,key.typed⟩
    let val : E .t_value := ⟨v,value.typed⟩
    let opt := F.Some_1 (Branch.bit free)
    let b := Branch.bit strict
    let final := F.out_void_1 (h.installed key free value)
    let create := F.spec_env_record_create_mutable_binding_3 h.whereAt name opt
    have someEq : opt.val = Concrete.present (flag free) := option_eq _
    have make : create.val = .node "spec_env_record_create_mutable_binding"
        [l,k,Concrete.present (flag free)] := by
      change op {} _ [l,k,opt.val] = _
      rw [someEq]
      exact node_eq r695 (three_ok live key.clean (option_clean _))
    refine ⟨F.spec_env_record_create_set_mutable_binding_5 h.whereAt name opt val b,final,
      ?_,Catch.void_eq result,
      .red_spec_env_record_create_set_mutable_binding _ _ _ _ _ _ _ _
        (F.out_void_1 (h.next key free))
        (((h.create key free fresh).iff make).mpr (Catch.void_eq init.state))
        (.red_spec_env_record_create_set_mutable_binding_1 _ _ _ _ _ _ _ _ ?_)⟩
    · change op {} _ [l,k,opt.val,v,flag strict] = _
      rw [someEq]
      exact node_eq r699 (Catch.five_ok live key.clean (option_clean _) value.clean bit)
    · exact ((h.rewrite key free strict value).iff
        (node_eq r711 (Catch.four_ok live key.clean value.clean bit))).mpr (Catch.void_eq result)
  · intro term o run input
    cases at_spec_env_record_create_set_mutable_binding run input (quiet rfl) with
    | red_spec_env_record_create_set_mutable_binding _ _ env name opt val b _ start make next =>
      obtain ⟨envEq,nameEq,optEq,valEq,bitEq⟩ := Catch.quint (unwrap r699 input).2
      have mid : start.val = normalOut (made st.val l d k free) emptyRV := by
        apply (h.create key free fresh).force make
        change op {} _ [env.val,name.val,opt.val] = _
        rw [envEq,nameEq,optEq]
        exact node_eq r695 (three_ok live key.clean (option_clean _))
      apply h.seed_tail (strict := strict) key value next
      change op {} _ [start.val,env.val,name.val,val.val,b.val] = _
      rw [envEq,nameEq,valEq,bitEq,mid]
      exact node_eq r700 (Catch.five_ok (Outcome.clean (.terminated init.state (.normal .empty)))
        live key.clean value.clean bit)

end JsProof.JSCert.Typed.Invariant.Local

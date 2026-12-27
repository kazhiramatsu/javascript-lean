import Test262ArraySearchExec

/-! Every observed result is backed by a method invocation on the heap
after receiver and argument evaluation. The search relation records the
visited indices, first match or exception, and final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchScripts
open Objects Values ArraySearch

variable {h t : Realm} {v : V} {c : Call} {i : ObjectId}

def Invoked (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start tr, c.request h = some (r,start) ∧ Searches ops start r tr ∧
    tr.keys.length ≤ budget ∧ (tr.result.map (answer r.method),tr.heap) = result

theorem call_iff (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval h = some result ↔ Invoked h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨r,start⟩,ready,done⟩
    obtain ⟨tr,search,room,eq⟩ := invoke_iff.mp done
    exact ⟨r,start,tr,ready,search,room,eq⟩
  · rintro ⟨r,start,tr,ready,search,room,eq⟩
    exact ⟨_,ready,invoke_iff.mpr ⟨tr,search,room,eq⟩⟩

theorem Invoked.deterministic {a b : Outcome State V}
    (left : Invoked h c a) (right : Invoked h c b) : a = b :=
  Option.some.inj (((call_iff _ _ _).mpr left).symm.trans ((call_iff _ _ _).mpr right))

theorem ordered {r : Request} (ok : c.request h = some (r,t)) :
    ∃ i holder receiver before args,
      c.holder.eval h = some (.object i,holder) ∧ ArrayScripts.isArray holder i = true ∧
      c.receiver i holder = some (receiver,before) ∧
      evalList Input.eval before c.args = some (args,t) ∧
      r = arguments c.method receiver args := by
  unfold Call.request at ok
  obtain ⟨⟨owner,holder⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases owner with
  | object id =>
    cases good : ArrayScripts.isArray holder id with
    | false => simp only [good] at rest; cases rest
    | true =>
      simp only [good] at rest
      obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp after
      obtain ⟨⟨args,final⟩,evaluated,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨id,holder,receiver,before,args,found,good,seen,evaluated,rfl⟩
  | _ => cases rest

theorem retained (m : Method) (receiver x y : V) (rest : List V) :
    arguments m receiver [] = ⟨m,receiver,.undef,none⟩ ∧
    arguments m receiver [x] = ⟨m,receiver,x,none⟩ ∧
    arguments m receiver (x :: y :: rest) = ⟨m,receiver,x,some y⟩ := ⟨rfl,rfl,rfl⟩

theorem ordinary_get {k : Key} {out : Outcome State V} :
    ops.get h i k = some out ↔
      Get ArrayScripts.noCalls h i k (.object i) h.nodes.length out := get_iff.symm

theorem wrapped {out : Outcome State ObjectId} (ok : ops.box h v = some out) :
    ∃ j o, Assign.wrapper proto v = some o ∧ out.1 = .normal j ∧
      h.node j = none ∧ out.2.node j = some o ∧
      out.2.extra = remember h.extra j v ∧
      ∀ k old, h.node k = some old → out.2.node k = some old :=
  Assign.freshBox_effect ok

theorem direct_forms (h : Realm) (args : List Term) :
    (Input.construct true args).eval h = (Input.construct false args).eval h := rfl

theorem constructed {args : List Term} {ctor : Bool} :
    (Input.construct ctor args).eval h = some (v,t) ↔
      ∃ vs next o, evalList Term.eval h args = some (vs,next) ∧
        Arrays.Constructs (some ArrayScripts.arrayProto) vs (some o) ∧
        ArrayScripts.allocate next o = (v,t) := by
  rw [Input.eval]
  constructor
  · intro ok
    obtain ⟨⟨vs,next⟩,found,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,created,done⟩ := Assign.bind_some_iff.mp tail
    exact ⟨vs,next,o,found,Arrays.construct_iff.mp created,Option.some.inj done⟩
  · rintro ⟨vs,next,o,found,created,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,found,
      Assign.bind_some_iff.mpr ⟨_,created.run,congrArg some done⟩⟩

theorem literal_slots {items : List (Option Term)} (ok : (Input.array items).eval h = some (v,t)) :
    ∃ vs next o id, elements h items = some (vs,next) ∧ ArrayScripts.allocate next o = (v,t) ∧
      v = .object id ∧ next.node id = none ∧ t.node id = some o ∧
      o.prototype = some ArrayScripts.arrayProto ∧ Arrays.lengthOf o = some (vs.length,true) ∧
      ∀ n, n < Arrays.maxLength →
        o.own (Assign.indexKey n) = (Arrays.slot vs n).map Descriptor.fresh := by
  rw [Input.eval] at ok
  obtain ⟨⟨vs,next⟩,found,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,created,done⟩ := Assign.bind_some_iff.mp tail
  have eq : ArrayScripts.allocate next o = (v,t) := Option.some.inj done
  obtain ⟨id,object,fresh,now,_⟩ := ArrayScripts.allocate_fresh next o
  rw [eq] at object now
  obtain ⟨size,proto⟩ := Arrays.literal_length created
  exact ⟨_,_,_,_,found,eq,object,fresh,now,proto,size,Arrays.literal_slot created⟩

end JsProof.Test262.SearchScripts

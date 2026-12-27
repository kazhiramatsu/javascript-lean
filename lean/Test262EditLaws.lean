import Test262EditExec

/-! Calls are justified by ordinary Get of a specific method and by
a complete execution of the bounded array algorithm. Receiver and
argument evaluation order is retained, including any borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.EditScripts
open Objects ArrayUpdate
open ArrayEdit (Steps)

variable {h t : Realm} {i : ObjectId} {k : Key} {c : Call} {r : Request} {x : V}

def Invoked (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start work, c.request h = some (r,start) ∧
    Executes ops start r result work ∧ work ≤ budget

theorem call_iff (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval h = some result ↔ Invoked h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨req,start⟩,ready,done⟩
    obtain ⟨n,steps,room⟩ := invoke_iff.mp done
    exact ⟨req,start,n,ready,steps,room⟩
  · rintro ⟨req,start,n,ready,steps,room⟩
    exact ⟨_,ready,invoke_iff.mpr ⟨n,steps,room⟩⟩

theorem Invoked.deterministic {a b : Outcome State V}
    (left : Invoked h c a) (right : Invoked h c b) : a = b :=
  Option.some.inj (((call_iff _ _ _).mpr left).symm.trans ((call_iff _ _ _).mpr right))

private theorem guarded {P : Prop} [Decidable P] {x : Unit}
    (ok : (guard P : Option Unit) = some x) : P := by
  by_cases yes : P
  · exact yes
  · unfold guard at ok
    rw [ite_eq_right yes] at ok
    cases ok

theorem ordered (ok : c.request h = some (r,t)) :
    ∃ i holder acquired receiver before args,
      c.holder.eval h = some (.object i,holder) ∧
      Get SearchEffects.total holder i (key c.method) (.object i) holder.nodes.length
        (.normal (.object (slot c.method)),acquired) ∧
      c.receiver acquired i = some (receiver,before) ∧
      SearchEffects.evalList SearchEffects.Input.eval before c.args = some (args,t) ∧
      r = ⟨c.method,receiver,args⟩ := by
  unfold Call.request at ok
  obtain ⟨⟨v,holder⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object id =>
    obtain ⟨⟨result,acquired⟩,read,after⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal target =>
      cases target with
      | object fn =>
        obtain ⟨_,same,tail⟩ := Assign.bind_some_iff.mp after
        have eq : fn = slot c.method := guarded same
        subst fn
        obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨⟨args,final⟩,evaluated,done⟩ := Assign.bind_some_iff.mp more
        cases done
        exact ⟨id,holder,acquired,receiver,before,args,first,SearchEffects.get_sound read,
          seen,evaluated,rfl⟩
      | _ => cases after
    | _ => cases after
  | _ => cases rest

theorem Invoked.actions (ran : Invoked h c (.normal x,t)) :
    ∃ req before plan ready, c.request h = some (req,before) ∧
      prepare ops before req = some (.normal plan,ready) ∧ plan.script.length ≤ budget ∧
      x = plan.answer ∧ Steps ops ready plan.script ⟨.normal (),t,plan.script⟩ := by
  obtain ⟨req,before,n,requested,steps,small⟩ := ran
  obtain ⟨plan,ready,prepared,returned,done,work⟩ := success steps
  exact ⟨req,before,plan,ready,requested,prepared,work ▸ small,returned,done⟩

theorem blocked_delete {o : Object} {d : Descriptor} (node : h.node i = some o)
    (found : o.own k = some d) (fixed : d.configurable = false) :
    erase h i k = some (.typeError,h) := by
  rw [erase,node,Option.map_some,deleteFrom,found]
  dsimp only
  rw [fixed]
  rfl

theorem removed {o : Object} {d : Descriptor} (node : h.node i = some o)
    (found : o.own k = some d) (ok : d.configurable = true) :
    erase h i k = some (.normal (),h.setNode i (o.erase k)) := by
  rw [erase,node,Option.map_some,deleteFrom,found]
  dsimp only
  rw [ite_eq_left ok]

theorem readonly {owner : ObjectId} {v : V} {en conf : Bool}
    (found : search h i k h.nodes.length = some (some ⟨owner,.data v false en conf⟩)) :
    put h i k x = some (.typeError,h) := by rw [put,found]; rfl

theorem getter_only {owner : ObjectId} {getter : Option ObjectId} {en conf : Bool}
    (found : search h i k h.nodes.length = some (some ⟨owner,.accessor getter none en conf⟩)) :
    put h i k x = some (.typeError,h) := by rw [put,found]; rfl

theorem strict_failure (h : Realm) (i : ObjectId) (after : Object) :
    update h i (false,after) = (.typeError,h.setNode i after) := rfl

end JsProof.Test262.EditScripts

import Test262RangeExec

/-! Calls are justified by ordinary Get of a specific method and by
a complete execution of the bounded array algorithm. Receiver and
argument evaluation order is retained, including any borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RangeScripts
open Objects ArrayRange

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
      evalInput h c.holder = some (.object i,holder) ∧
      Get SearchEffects.total holder i (key c.method) (.object i) holder.nodes.length
        (.normal (.object (slot c.method)),acquired) ∧
      c.receiver acquired i = some (receiver,before) ∧
      SearchEffects.evalList evalInput before c.args = some (args,t) ∧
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
      x = plan.answer ∧ Steps ops ready plan.script (.normal (),t) := by
  obtain ⟨req,before,n,requested,steps,small⟩ := ran
  obtain ⟨plan,ready,prepared,returned,done,work⟩ := success steps
  exact ⟨req,before,plan,ready,requested,prepared,work ▸ small,returned,done⟩

theorem normal_iff (h : Realm) (c : Call) (v : V) (t : Realm) :
    normal h c = some (v,t) ↔ Invoked h c (.normal v,t) := by
  rw [← call_iff,normal]
  cases reply : c.eval h with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    obtain ⟨out,final⟩ := pair
    cases out with
    | normal => exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

end JsProof.Test262.RangeScripts

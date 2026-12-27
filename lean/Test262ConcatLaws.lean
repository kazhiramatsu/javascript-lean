import Test262ConcatExec

/-! Calls are justified by ordinary Get of a specific method and by
a complete execution of the bounded array algorithm. Receiver and
argument evaluation order is retained, including any borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ConcatScripts
open Objects ArrayConcat

variable {h t : Realm} {i : ObjectId} {k : Key} {c : Call} {r : Request} {x : V}

def Invoked (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start, c.request h = some (r,start) ∧
    Checked ops start r.receiver r.args budget result

theorem call_iff (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval h = some result ↔ Invoked h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨req,start⟩,ready,done⟩
    exact ⟨req,start,ready,ArrayConcat.request_iff.mp done⟩
  · rintro ⟨req,start,ready,steps⟩
    exact ⟨_,ready,ArrayConcat.request_iff.mpr steps⟩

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
      Get SearchEffects.total holder i key (.object i) holder.nodes.length
        (.normal (.object slot),acquired) ∧
      c.receiver acquired i = some (receiver,before) ∧
      SearchEffects.evalList evalInput before c.args = some (args,t) ∧
      r = ⟨receiver,args⟩ := by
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
        have eq : fn = slot := guarded same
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
    ∃ req before i target boxed ready final work, c.request h = some (req,before) ∧
      ArraySearch.toObject ops.range.edit.base before req.receiver = some (.normal i,boxed) ∧
      ops.range.edit.allocate boxed i 0 = some (.normal target,ready) ∧
      All ops target ready 0 (.object i :: req.args) final work ∧
      ops.range.edit.put final target Assign.lengthKey (ArrayCallback.indexValue work) =
        some (.normal (),t) ∧ x = .object target ∧ work ≤ budget := by
  obtain ⟨req,before,requested,checked⟩ := ran
  obtain ⟨n,steps,small⟩ := checked.success
  obtain ⟨i,target,boxed,ready,final,box,allocated,all,last,result⟩ := steps.success
  exact ⟨req,before,i,target,boxed,ready,final,n,requested,box,allocated,all,last,result,small⟩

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

end JsProof.Test262.ConcatScripts

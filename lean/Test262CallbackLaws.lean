import Test262CallbackRuntimeLaws

/-! Every observed result is backed by a method invocation on the heap
after receiver and argument evaluation. The invocation relation records
visited indices, callback arguments, completion and final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values ArrayCallback

variable {h t : Realm} {functions : Table} {c : Call}

def Invoked (functions : Table) (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start tr, c.request h = some (r,start) ∧ Executes (ops functions) start r tr ∧
    tr.events.length ≤ SearchScripts.budget ∧ (tr.result,tr.heap) = result

theorem call_iff (functions : Table) (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval functions h = some result ↔ Invoked functions h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨r,start⟩,ready,done⟩
    obtain ⟨tr,search,room,eq⟩ := invoke_iff.mp done
    exact ⟨r,start,tr,ready,search,room,eq⟩
  · rintro ⟨r,start,tr,ready,search,room,eq⟩
    exact ⟨_,ready,invoke_iff.mpr ⟨tr,search,room,eq⟩⟩

theorem Invoked.deterministic {a b : Outcome State V}
    (left : Invoked functions h c a) (right : Invoked functions h c b) : a = b :=
  Option.some.inj (((call_iff _ _ _ _).mpr left).symm.trans ((call_iff _ _ _ _).mpr right))

theorem ordered {r : Request} (ok : c.request h = some (r,t)) :
    ∃ i holder receiver before args,
      c.holder.eval h = some (.object i,holder) ∧ ArrayScripts.isArray (SearchEffects.project holder) i = true ∧
      c.receiver i holder = some (receiver,before) ∧
      SearchEffects.evalList SearchEffects.Input.eval before c.args = some (args,t) ∧
      r = arguments c.method receiver args := by
  unfold Call.request at ok
  obtain ⟨⟨owner,holder⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases owner with
  | object id =>
    cases good : ArrayScripts.isArray (SearchEffects.project holder) id with
    | false => simp only [good] at rest; cases rest
    | true =>
      simp only [good] at rest
      obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp after
      obtain ⟨⟨args,final⟩,evaluated,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨id,holder,receiver,before,args,found,good,seen,evaluated,rfl⟩
  | _ => cases rest

end JsProof.Test262.CallbackScripts

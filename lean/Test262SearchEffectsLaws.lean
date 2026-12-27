import Test262SearchEffectsTrace

/-! Every observed result is backed by a method invocation on the heap
after receiver and argument evaluation. The search relation records the
visited indices, first match or exception, and final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values ArraySearch

variable {h t : Realm} {v : V} {c : Call} {i : ObjectId}

def Invoked (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start tr, c.request h = some (r,start) ∧ Searches ops start r tr ∧
    tr.keys.length ≤ SearchScripts.budget ∧ (tr.result.map (answer r.method),tr.heap) = result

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
      c.holder.eval h = some (.object i,holder) ∧ ArrayScripts.isArray (project holder) i = true ∧
      c.receiver i holder = some (receiver,before) ∧
      evalList Input.eval before c.args = some (args,t) ∧
      r = SearchScripts.arguments c.method receiver args := by
  unfold Call.request at ok
  obtain ⟨⟨owner,holder⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases owner with
  | object id =>
    cases good : ArrayScripts.isArray (project holder) id with
    | false => simp only [good] at rest; cases rest
    | true =>
      simp only [good] at rest
      obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp after
      obtain ⟨⟨args,final⟩,evaluated,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨id,holder,receiver,before,args,found,good,seen,evaluated,rfl⟩
  | _ => cases rest

theorem exact_error {e : Fault} {result : Objects.Completion V}
    (ok : matchesError t e result = true) :
    (result = .typeError ∧ e = .typeError) ∨
    ∃ id tag, result = .throwValue (.object id) ∧
      t.extra.errors.find? (fun p => p.1 == id) = some (tag,e) := by
  cases result with
  | normal => cases ok
  | typeError =>
    change (e == Fault.typeError) = true at ok
    exact .inl ⟨rfl,beq_iff_eq.mp ok⟩
  | throwValue value =>
    cases value with
    | object id =>
      rw [matchesError] at ok
      cases found : t.extra.errors.find? (fun p => p.1 == id) with
      | none => rw [found] at ok; cases ok
      | some pair =>
        obtain ⟨tag,label⟩ := pair
        rw [found] at ok
        have eq : label = e := beq_iff_eq.mp ok
        subst label
        exact .inr ⟨id,tag,rfl,found⟩
    | _ => cases ok

theorem Invoked.nonempty {result : Outcome State V} (steps : Invoked h c result) :
    ∃ i ready, c.holder.eval h = some (.object i,ready) ∧
      ArrayScripts.isArray (project ready) i = true := by
  obtain ⟨_,_,_,prepared,_⟩ := steps
  obtain ⟨i,ready,_,_,_,holder,actual,_⟩ := ordered prepared
  exact ⟨i,ready,holder,actual⟩

end JsProof.Test262.SearchEffects

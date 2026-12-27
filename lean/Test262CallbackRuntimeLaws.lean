import Test262CallbackExec

/-! Frame, invocation and output allocation facts. Output arrays start
with holes. Their data properties are defined without inherited setter
dispatch. Callback failure preserves the effects of the body prefix. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values ArrayCallback

variable {h t : Realm} {f : Frame} {id : String} {i n : Nat} {x v : V}
  {call : Invocation} {functions : Table} {code : Callback}

theorem shadow (bound : parameter id f.params f.call.args = some x) :
    f.lookup h id = some x := by rw [Frame.lookup,bound]

theorem missing_actual (id : String) (rest : List String) :
    parameter id (id :: rest) [] = some .undef := by rw [parameter]; exact ite_eq_left rfl

theorem first_actual (id : String) (rest : List String) (x : V) (tail : List V) :
    parameter id (id :: rest) (x :: tail) = some x := by rw [parameter]; exact ite_eq_left rfl

theorem free (outside : parameter id f.params f.call.args = none) :
    f.lookup h id = SearchEffects.lookup h id := by rw [Frame.lookup,outside]

theorem skipped {part right : Part} {andOp : Bool} (left : part.eval f h = some (x,t))
    (stop : truth x ≠ andOp) :
    Formula.eval f h ⟨part,some (andOp,right)⟩ = some (x,t) := by
  rw [Formula.eval]
  dsimp only
  rw [left]
  exact ite_eq_right (fun eq => stop (beq_iff_eq.mp eq))

theorem continued {part right : Part} {andOp : Bool} (left : part.eval f h = some (x,t))
    (go : truth x = andOp) :
    Formula.eval f h ⟨part,some (andOp,right)⟩ = right.eval f t := by
  rw [Formula.eval]
  dsimp only
  rw [left]
  exact ite_eq_left (beq_iff_eq.mpr go)

theorem effects_append {before : List Action} (prefixDone : effects f h before = some t)
    (after : List Action) : effects f h (before ++ after) = effects f t after := by
  induction before generalizing h with
  | nil => cases prefixDone; rfl
  | cons a rest ih =>
    obtain ⟨next,ok,tail⟩ := Assign.bind_some_iff.mp prefixDone
    rw [List.cons_append,effects,ok]
    exact ih tail

theorem registered {table : Table} (ok : register functions h id code = some (table,t)) :
    ∃ j, h.node j = none ∧ t.node j = some (routine code.params.length) ∧
      lookupCode table j = some code ∧
      t.extra.base.names = (id,.object j) :: h.extra.base.names := by
  unfold register at ok
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  refine ⟨h.nodes.length,h.allocate_fresh (routine code.params.length),h.node_allocate _,?_,rfl⟩
  rw [lookupCode,List.find?_cons]
  dsimp only
  rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
  rfl

theorem binding_hit {name : String} {rest : List (String × V)}
    (entry : h.extra.base.names = (id,x) :: rest) (hit : (id == name) = true) :
    SearchEffects.lookup h name = some x := by
  unfold SearchEffects.lookup ArrayScripts.lookup
  change (h.extra.base.names.find? (fun pair => pair.1 == name)).map Prod.snd = _
  rw [entry,List.find?_cons]
  dsimp only
  rw [hit]
  rfl

theorem known_callback (target : call.callback = .object i)
    (known : lookupCode functions i = some code) :
    invokeCallback functions h call = code.run h i call := by
  unfold invokeCallback
  rw [target]
  dsimp only
  rw [known]

theorem selects {test : Formula} (ok : test.eval f h = some (v,t)) (yes no : Body) :
    Body.eval f h (.branch test yes no) = if truth v then yes.eval f t else no.eval f t := by
  rw [Body.eval,ok]
  rfl

theorem falls_through {first : Body} (done : first.eval f h = some (none,t)) (rest : Body) :
    Body.eval f h (.seq first rest) = rest.eval f t := by
  rw [Body.eval,done]
  rfl

theorem exits {first : Body} {r : Objects.Completion V}
    (done : first.eval f h = some (some r,t)) (rest : Body) :
    Body.eval f h (.seq first rest) = some (some r,t) := by
  rw [Body.eval,done]
  rfl

theorem body_failure {kind : Fault} {params : List String} {body : List Action}
    (target : call.callback = .object i)
    (known : lookupCode functions i = some ⟨params,.seq (.actions body) (.finish (.fail kind))⟩)
    (committed : effects ⟨params,call⟩ (SearchEffects.note h i call.thisArg) body = some t) :
    invokeCallback functions h call = some (SearchEffects.raised t kind) := by
  rw [known_callback target known,Callback.run]
  dsimp only [Body.eval]
  rw [committed]
  rfl

theorem fresh_array {receiver : ObjectId} (small : n ≤ Arrays.maxLength)
    (created : allocate h receiver n = some (.normal i,t)) :
    ∃ o, h.node i = none ∧ t.node i = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      o.prototype = some ArrayScripts.arrayProto ∧
      ∀ k, k < Arrays.maxLength → o.own (Assign.indexKey k) = none := by
  rw [allocate,ite_eq_left small] at created
  cases created
  let o := Arrays.build (some ArrayScripts.arrayProto) n []
  refine ⟨o,h.allocate_fresh o,h.node_allocate o,Arrays.build_length _ _ small,rfl,?_⟩
  intro k inside
  exact Arrays.build_slot (xs := []) _ _ (Nat.zero_le _) inside

theorem created_entry (ok : create h i n v = some (.normal (),t)) :
    ∃ o, t.node i = some o ∧ o.own (Assign.indexKey n) = some (.fresh v) := by
  unfold create at ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,hit,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨after,updated,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact ⟨after,Heap.node_setNode hit _,SearchEffects.updated_slot updated⟩

end JsProof.Test262.CallbackScripts

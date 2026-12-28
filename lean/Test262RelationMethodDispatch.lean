import Test262RelationMethodRealm

/-!
Operational consequences that distinguish the two lookups. GetMethod may throw even when the left operand is primitive. The ordinary intrinsic, once selected, skips a prototype read on this same operand. The retained state after a throwing getter contains the prior assertion and flag write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationMethod
open Values (Text Datum Number)
open Objects
open RelationOrder (InstanceOps V key units tag method)

variable {h s t : Store} {i v fn : ObjectId} {arg e : V} {d : Datum}

theorem ownGetter {k : Key} {o : Object} {setter a b}
    (hit : h.node i = some o)
    (getter : o.own k = some (.accessor (some fn) setter a b)) :
    Get callback h i k (.object i) h.nodes.length (callback fn (.object i) [] h) := by
  have valid := Heap.node_lt hit
  cases n : h.nodes.length with
  | zero => rw [n] at valid; exact False.elim (Nat.not_lt_zero _ valid)
  | succ => exact ⟨some ⟨i,_⟩,.own hit getter,.getter⟩

theorem handler_failure
    (first : Get callback h i tag (.object i) h.nodes.length (.throwValue e,t)) :
    run h arg i = some (.throwValue e,t) :=
  InstanceOps.get_abrupt (ops := ops) (read_iff.mpr first)

theorem forwarded
    (first : Get callback h i tag (.object i) h.nodes.length (.normal (.object fn),s))
    (valid : callable s fn = true) (user : (fn == method) = false) :
    run h arg i = some (Outcome.map truth (callback fn (.object i) [arg] s)) := by
  have hit : ops.handler h i = some (.normal (.object fn),s) := read_iff.mpr first
  rw [run,InstanceOps.forwarded hit valid]
  change invoke s fn i arg = _
  rw [invoke,user]; rfl

theorem singleCall
    (first : Get callback h i tag (.object i) h.nodes.length (.normal (.object fn),s))
    (valid : callable s fn = true) (user : (fn == method) = false)
    (recording : s.extra.code.lookup fn = some .record) :
    ∃ u, run h arg i = some (.normal false,u) ∧
      u.extra.events = ⟨fn,.object i,[arg]⟩::s.extra.events ∧
      u.extra.arguments = some s.nodes.length ∧ u.node s.nodes.length = some (argumentsObject arg) := by
  let before := enter s fn (.object i) [arg]
  let after := (capture before arg).2
  have call : callback fn (.object i) [arg] s = capture before arg := by
    simp only [callback,recording,before]
  refine ⟨after,?_,rfl,rfl,?_⟩
  · rw [forwarded first valid user,call]; rfl
  · exact before.node_allocate (argumentsObject arg)

theorem response_truth {reply : Reply}
    (first : Get callback h i tag (.object i) h.nodes.length (.normal (.object fn),s))
    (valid : callable s fn = true) (user : (fn == method) = false)
    (code : s.extra.code.lookup fn = some (.handler reply)) :
    run h arg i = some (Outcome.map truth (response (enter s fn (.object i) [arg]) reply)) := by
  rw [forwarded first valid user]
  simp only [callback,code]

theorem null_missing (first : Get callback h i tag (.object i) h.nodes.length
      (.normal (.primitive .null),s)) (no : callable s i = false) :
    run h arg i = some (.typeError,s) := by
  have hit : ops.handler h i = some (.normal (.primitive .null),s) := read_iff.mpr first
  rw [run,InstanceOps.run,hit]
  change ops.fallback s i arg = _
  unfold InstanceOps.fallback
  change (if callable s i then _ else _) = _
  rw [no]; rfl

theorem intrinsic
    (first : Get callback h 10 tag (.object 10) h.nodes.length (.normal (.object method),s)) :
    run h arg 10 = HasInstance.run ordinary s (.object 10) arg := by
  have hit : ops.handler h 10 = some (.normal (.object method),s) := read_iff.mpr first
  rw [run,InstanceOps.forwarded hit (by rfl)]
  rfl

theorem primitive_skips
    (first : Get callback h 10 tag (.object 10) h.nodes.length (.normal (.object method),s)) :
    run h (.primitive d) 10 = some (.normal false,s) := by
  rw [intrinsic first]
  exact HasInstance.primitive rfl rfl (by intro j e; cases e)

theorem prototype_failure
    (first : Get callback h 10 tag (.object 10) h.nodes.length (.normal (.object method),s))
    (second : Get callback s 10 (key "prototype") (.object 10) s.nodes.length (.throwValue e,t)) :
    run h (.object v) 10 = some (.throwValue e,t) := by
  rw [intrinsic first]
  exact HasInstance.getter_fault rfl rfl (read_iff.mpr second)

theorem checked_failure
    (first : Get callback h 10 tag (.object 10) h.nodes.length (.normal (.object method),s))
    {o setter a b} (node : s.node 10 = some o)
    (getter : o.own (key "prototype") = some (.accessor (some fn) setter a b))
    (script : s.extra.code.lookup fn = some (.getter true .dummy))
    (before : s.extra.checked = false) :
    ∃ u, run h (.object v) 10 = some (.throwValue (.object s.nodes.length),u) ∧
      u.extra.checked = true ∧ u.extra.events = ⟨fn,.object 10,[]⟩::s.extra.events := by
  let changed := mark (enter s fn (.object 10) []) true
  have invokes : callback fn (.object 10) [] s = raise changed .dummy := by
    simp only [callback,script,access,enter,before,changed,Bool.and_false,Bool.false_eq_true,ite_false]
  have got := ownGetter node getter
  rw [invokes] at got
  exact ⟨(raise changed .dummy).2,prototype_failure first got,rfl,rfl⟩

theorem prototype_walk {p : ObjectId} {b : Bool}
    (first : Get callback h 10 tag (.object 10) h.nodes.length (.normal (.object method),s))
    (second : Get callback s 10 (key "prototype") (.object 10) s.nodes.length (.normal (.object p),t))
    {u} (answered : run h (.object v) 10 = some (.normal b,u)) :
    u = t ∧ (b = true ↔ Reach t v p) := by
  have got : ordinary.prototype s 10 = some (.normal (.object p),t) := read_iff.mpr second
  have path : HasInstance.route ordinary s (.object 10) (.object v) = .inspect 10 v := rfl
  rw [intrinsic first,HasInstance.run,path] at answered
  change (ordinary.prototype s 10).bind _ = _ at answered
  rw [got] at answered
  exact HasInstance.ordinary_iff (p := p) answered

end JsProof.Test262.RelationMethod

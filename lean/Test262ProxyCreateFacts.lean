import Test262ProxyCreateLinks

/-!
Allocation does not dereference the operand's proxy slots. The same result
therefore applies to a live or a revoked operand. Helper deletion is observable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s : World} {i : Nat} {c : Cell}

theorem wraps_proxy (hit : cell s.cells i = some c) (handler : Entity) :
    Makes s .constructor (some (.proxy i)) (some handler)
      (.ok (allocate s (.proxy i) handler c.shape .constructor)) := by
  apply Makes.object (by intro h; cases h)
  rw [World.shape]
  exact repack hit rfl

theorem wraps_revoked (hit : cell s.cells i = some c) (held : c.held = true)
    (handler : Entity) :
    cell (revoked s i).cells i = some {c with slots := none, held := false} ∧
    Makes (revoked s i) .revocable (some (.proxy i)) (some handler)
      (.ok (allocate (revoked s i) (.proxy i) handler c.shape .revocable)) := by
  constructor
  · have now := cleared hit
    rw [Cell.revoke,held] at now
    exact now
  · exact .object (by intro eq; cases eq) (shape_preserved hit)

theorem any_handler (handler : Entity) :
    Makes s .constructor (some .empty) (some handler)
      (.ok (allocate s .empty handler .ordinary .constructor)) :=
  .object (by intro eq; cases eq) rfl

theorem shape_allocated (t h : Entity) (cap : Shape) (form : Form) :
    (allocate s t h cap form).2.shape (.proxy s.cells.length) = some cap := by
  cases form <;> rw [World.shape] <;> exact repack (new_cell s.cells _) rfl

theorem old_proxy_untouched {j} (hit : cell s.cells j = some c) (t h : Entity)
    (cap : Shape) (form : Form) :
    cell (allocate s t h cap form).2.cells j = some c := by
  cases form <;> exact old_cell hit _

theorem still_callable (hit : cell s.cells i = some c)
    (held : c.held = true) (yes : c.shape.canCall = true) :
    ((revoked s i).shape (.proxy i)).map Shape.typeOf = some (str "function") ∧
    call (revoked s i) (s.cells.length+1) (.proxy i) = some (.error .revoked,revoked s i) := by
  refine ⟨?_,call_after_revoke hit held yes _⟩
  rw [shape_preserved hit]
  change some c.shape.typeOf = _
  rw [Shape.typeOf,yes]; rfl

theorem application {s : World} {i c} (hit : cell s.cells i = some c)
    (shape : c.shape = .callable) (live : c.slots = some (.eval,.empty)) (fuel : Nat) :
    call s (fuel+2) (.proxy i) = some (.ok .undef,s) ∧
    construct s (.proxy i) = some (.error .notConstructor,s) := by
  constructor
  · rw [call]; refine repack hit ?_
    rw [shape,live]
    rfl
  · have found : s.shape (.proxy i) = some .callable := by
      rw [World.shape]
      refine repack hit ?_
      rw [shape]; rfl
    unfold construct
    exact repack found rfl

theorem order_and_parent (s : World) :
    (s.names .ctor).map ordered = some true ∧ (s.names .factory).map ordered = some true ∧
    s.inspect .ctor .parent = some (.object GeneratorMeta.functionProto) ∧
    s.inspect .ctor (.ownPrototype false) = some (flag false) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem revoker_fields :
    revokerObject.own (key "length") = some (.data (num 0) false false true) ∧
    revokerObject.own (key "name") = some (.data (str "") false false true) ∧
    revokerObject.own (key "prototype") = none ∧
    ordered revokerObject.creationOrder = true := ⟨rfl,rfl,rfl,rfl⟩

theorem probe_deleted {r k q d t}
    (hit : verify s r k q = some (i,d,t)) (configurable : d.configurable = true)
    (deletes : q.deletes = true) :
    ∃ o, t.core.heap.node i = some o ∧ o.own k = none := by
  obtain ⟨_,_,_,ok,_,_⟩ := verified hit
  obtain ⟨_,_,_,_,_,_,_,_,_,desc,_,_,_,_,last,final⟩ := ok
  rw [desc] at configurable
  rw [deletes,ite_eq_left rfl] at last
  obtain ⟨_,o,_,node,missing⟩ := last
  rw [final]
  refine ⟨o,node,?_⟩
  have absent := missing.trans configurable
  cases h : o.own k with
  | some _ => rw [h] at absent; cases absent
  | none => rfl

theorem checked_links {helper p} (ok : Program.check p helper = true) :
    ∃ es t, p.run helper = some (es,t) ∧ Linked t.cells ∧
      es.length = (p.commands.filter Command.observes).length := by
  obtain ⟨_,es,t,valid,count⟩ := check_iff.mp ok
  exact ⟨es,t,execute_iff.mpr valid,valid.linked True.intro,count⟩
end JsProof.Test262.ProxyCreate

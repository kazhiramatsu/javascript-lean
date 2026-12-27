import Test262ProxyPrototypeOrder

/-!
Consequences at the ordinary boundary, forwarders, instanceof and
handler lookup. Any wrapper recursion that runs out of budget is refused.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s t : World} {i goal fuel : Nat} {p : Option ObjectId}
  {q : Query} {events : List Event} {reason : Error} {link : Link} {h : Handler}

theorem changed {answer}
    (hit : setParent s i p = some (answer,t)) :
    Prototypes.Modified s.heap i p (.normal answer,t.heap) := by
  rw [setParent] at hit
  obtain ⟨_,_,hit⟩ := unpack hit
  obtain ⟨_,_,hit⟩ := unpack hit
  obtain ⟨⟨r,heap⟩,updated,hit⟩ := unpack hit
  cases r with
  | typeError | throwValue => cases hit
  | normal =>
    cases hit
    exact Prototypes.set_sound updated

theorem rejected {o} (node : s.heap.node i = some o)
    (open' : o.extensible = true) (hit : setParent s i p = some (false,t)) :
    Prototypes.leads s.heap p i ∧ t.heap = s.heap := by
  have step := changed hit
  generalize u : t.heap = heap at step ⊢
  cases step with
  | closed found _ shut =>
    cases Option.some.inj (node.symm.trans found)
    exact False.elim (Bool.noConfusion (open'.symm.trans shut))
  | cycle _ _ _ path => exact ⟨path,rfl⟩

theorem absent_link
    (live : s.link i = some link) (handler : find link.handler s.handlers = some h)
    (absent : findTrap h q.method = .missing ∨ ∃ b, findTrap h q.method = .absent b) :
    select s i q = some (.forward link.target) := by
  rw [select,live]
  refine repack handler ?_
  rcases absent with none' | ⟨_,none'⟩ <;> rw [none'] <;> rfl

theorem forwarded
    (live : s.link i = some link) (handler : find link.handler s.handlers = some h)
    (absent : findTrap h q.method = .missing ∨ ∃ b, findTrap h q.method = .absent b) :
    drive (fuel+1) s i q = drive fuel s link.target q := by
  rw [drive,layer,absent_link live handler absent]
  rfl

theorem lookup_abrupt
    (live : s.link i = some link) (handler : find link.handler s.handlers = some h)
    (getter : findTrap h q.method = .getterThrows) :
    runMethod s i q = some (raisedGetter s i link.handler q) := by
  apply runMethod_iff.mpr
  apply Layer.getter
  rw [select,live]
  refine repack handler ?_
  rw [getter]; rfl

theorem instance_abrupt (hit : runMethod s i .get = some (.abrupt reason,events,t)) :
    walk goal (fuel+1) s i = some (.abrupt reason,events,t) := by
  rw [walk]; exact repack hit rfl

theorem instance_hit (hit : runMethod s i .get = some (.normal (.object goal),events,t)) :
    walk goal (fuel+1) s i = some (prepend events (ok t (flag true))) := by
  rw [walk]; refine repack hit ?_; apply proceed_normal
  dsimp only [asProto,Bind.bind,Option.bind]
  rw [ite_eq_left (show (goal == goal) = true from Nat.beq_refl _)]; rfl

theorem instance_end (hit : runMethod s i .get = some (.normal (.primitive .null),events,t)) :
    walk goal (fuel+1) s i = some (prepend events (ok t (flag false))) := by
  rw [walk]; refine repack hit ?_; apply proceed_normal; rfl

theorem instance_step {j out} (hit : runMethod s i .get = some (.normal (.object j),events,t))
    (neq : j ≠ goal) (later : walk goal fuel t j = some out) :
    walk goal (fuel+1) s i = some (prepend events out) := by
  rw [walk]; refine repack hit ?_; apply proceed_normal
  dsimp only [asProto,Bind.bind,Option.bind]
  have diff : (j == goal) ≠ true := fun eq => neq (Nat.eq_of_beq_eq_true eq)
  rw [ite_eq_right diff]; exact later
end JsProof.Test262.ProxyPrototype

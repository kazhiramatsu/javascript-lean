import ObjectHasInstance

/-! Testing an ordinary constructor's own prototype with instanceof.
The walk begins one edge above the tested value and cannot find that
value again on an acyclic prototype chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HasInstance
variable {S : Type} {ops : Ops S} {h : Heap S} {i p : ObjectId}

structure Ordinary (ops : Ops S) (h : Heap S) (i p : ObjectId) : Prop where
  callable : ops.callable h i = true
  unbound : ops.target h i = none
  property : ops.prototype h i = some (.normal (.object p),h)
  walk : ops.walk h p p = ordinaryWalk h p p

theorem self_iff (ordinary : Ordinary ops h i p) :
    run ops h (.object i) (.object p) = some (.normal false,h) ↔
      Lineage.contains h p p = some false := by
  rw [run,route]
  rw [ordinary.callable,ordinary.unbound]
  change (ops.prototype h i).bind (next ops p) = _ ↔ _
  rw [ordinary.property,Option.bind_some,next,ordinary.walk,ordinaryWalk]
  cases observed : Lineage.contains h p p with
  | none => constructor <;> intro bad <;> cases bad
  | some b => cases b <;> constructor <;> intro hit <;> first | rfl | cases hit

theorem acyclic_self (ordinary : Ordinary ops h i p)
    (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some p)) :
    ResultOf ops h (.object i) (.object p) (.normal false,h) := by
  apply run_iff.mp
  apply (self_iff ordinary).mpr
  obtain ⟨b,hit,spec⟩ := Lineage.contains_total linked acyclic valid p
  cases b with
  | false => exact hit
  | true => exact False.elim (acyclic _ (spec.mp rfl))

end JsProof.Objects.HasInstance

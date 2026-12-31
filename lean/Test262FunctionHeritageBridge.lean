import Test262FunctionHeritageStorage

/-! Specialize InstanceofOperator to an inherited ordinary method. A match is equivalent to reaching the current prototype in the final heap. No assumption is made about the original value of that slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

theorem inherited {ops : HasInstance.Ops Unit} {h i method x}
    (slot : Picked h i tag method) (valid : ops.callable h method = true) :
    (hooks method ops).run h x (.object i) = HasInstance.run ops h (.object i) x := by
  have handler : (hooks method ops).handler h i = some (.normal (.object method),h) :=
    get_iff.mp slot
  rw [RelationOrder.InstanceOps.forwarded handler valid]
  change (if method == method then _ else _) = _
  exact ite_eq_left (show (method == method) = true from Nat.beq_refl _)

theorem reaches {callable : ObjectId → Bool} {h i j method p b t}
    (slot : Picked h i tag method) (valid : callable method = true) (fun_ : callable i = true)
    (proto : Picked h i (key "prototype") p)
    (answer : (hooks method (ordinary callable)).run h (.object j) (.object i) =
       some (.normal b,t)) :
    HasInstance.ResultOf (ordinary callable) h (.object i) (.object j) (.normal b,t) ∧
    t = h ∧ (b = true ↔ Reach h j p) := by
  rw [inherited slot valid] at answer
  refine ⟨HasInstance.run_iff.mp answer,?_⟩
  have got : (ordinary callable).prototype h i = some (.normal (.object p),h) :=
    get_iff.mp proto
  have route : HasInstance.route (ordinary callable) h (.object i) (.object j) =
      .inspect i j := by
    change (if callable i then _ else _) = _
    rw [ite_eq_left fun_]
    rfl
  rw [HasInstance.run,route] at answer
  change ((ordinary callable).prototype h i).bind (HasInstance.next (ordinary callable) j) = _ at answer
  rw [got] at answer
  exact HasInstance.ordinary_iff answer

end JsProof.Test262.FunctionHeritage

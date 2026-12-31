import Test262FunctionHeritageConstruct

/-! Membership is evaluated with the final public binding. Its boolean agrees with the potentially indirect prototype chain. The witness also records the ordinary operation and its unmodified heap. -/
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

def report (h : Store) (j : ObjectId) (k : Which) : Option Bool := do
  let f ← locate h k
  guard (decide (f = k.id))
  guard (decide (project h f tag = some method))
  let _ ← project h f (key "prototype")
  let (.normal b,_) ← ops.run h (.object j) (.object f) | none
  return b

def Reported (h : Store) (j : ObjectId) (k : Which) (b : Bool) :=
  Located h k k.id ∧ Picked h k.id tag method ∧
  ops.Applied h (.object j) (.object k.id) (.normal b,h) ∧
  HasInstance.ResultOf (ordinary callable) h (.object k.id) (.object j) (.normal b,h) ∧
  ∃ p, Picked h k.id (key "prototype") p ∧ (b = true ↔ Reach h j p)

theorem reported {h j k b} (hit : report h j k = some b) : Reported h j k b := by
  unfold report at hit
  obtain ⟨f,a,r⟩ := unpack hit
  obtain ⟨_,d,r⟩ := unpack r
  have id : f = k.id := of_decide_eq_true (GeneratorMeta.guarded d)
  subst f
  obtain ⟨_,e,r⟩ := unpack r
  have slot := picked (of_decide_eq_true (GeneratorMeta.guarded e))
  obtain ⟨p,g,r⟩ := unpack r
  obtain ⟨⟨reply,t⟩,run,r⟩ := unpack r
  cases reply with
  | normal x =>
    cases r
    have yes : callable k.id = true := by cases k <;> rfl
    obtain ⟨used,eq,chain⟩ := reaches slot rfl yes (picked g) run
    subst t
    exact ⟨located a,slot,RelationOrder.InstanceOps.run_iff.mp run,used,p,picked g,chain⟩
  | _ => cases r

end JsProof.Test262.FunctionHeritage

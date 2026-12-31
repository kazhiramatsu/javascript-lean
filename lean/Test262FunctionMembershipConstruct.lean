import Test262FunctionMembershipDirect

/-! A fresh ordinary constructor instance is compared both by the operator and through the inherited symbol method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def created : Store := (initial.allocate {prototype := some 10}).2

def Constructed :=
  FunctionNew.Base.Constructed FunctionSurface.call FunctionHeritage.emptyBody 0 localFn 4
    initial (.normal (.object 15),created)

theorem constructed : Constructed := FunctionNew.Base.construct_iff.mp rfl

def checkNew (operator directCall : Bool) :=
  decide (operator = true) && decide (directCall = true)

def CheckedNew (operator directCall : Bool) :=
  Constructed ∧ Picked created localFn tag method ∧
  instanceOps.Applied created (.object 15) (.object localFn) (.normal operator,created) ∧
  HasInstance.ResultOf base created (.object localFn) (.object 15) (.normal directCall,created) ∧
  Reach created 15 10

theorem checkedNew {operator directCall} (ok : checkNew operator directCall = true) :
    CheckedNew operator directCall := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have yes : operator = true := of_decide_eq_true a
  have also : directCall = true := of_decide_eq_true b
  subst operator directCall
  have slot : Picked created localFn tag method := get_iff.mpr rfl
  have proto : Picked created localFn (key "prototype") 10 := get_iff.mpr rfl
  have ran : instanceOps.run created (.object 15) (.object localFn) = some (.normal true,created) :=
    by rfl'
  have both := FunctionHeritage.reaches (callable:=callable) slot rfl rfl proto ran
  exact ⟨constructed,slot,RelationOrder.InstanceOps.run_iff.mp ran,both.1,both.2.2.mp rfl⟩

end JsProof.Test262.FunctionMembership

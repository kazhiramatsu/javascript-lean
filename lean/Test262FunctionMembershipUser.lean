import Test262FunctionMembershipOverride

/-! An ordinary object need not be callable if the well-known symbol resolves to a callable method. The primitive left operand does not bypass the custom method. A missing handler on a non-callable right operand throws. -/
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

def user := (initial.allocate (plainObj [(tag,.fresh (.object overrideFn))])).2

def custom (answer : Bool) : RelationOrder.InstanceOps Unit :=
  { instanceOps with invoke := fun h f self _ =>
      if f = overrideFn ∧ self = 15 then some (.normal answer,h) else none }

theorem overridden (answer : Bool) (left : V) :
    callable 15 = false ∧ Picked user 15 tag overrideFn ∧
    (custom answer).Applied user left (.object 15) (.normal answer,user) :=
  ⟨rfl,get_iff.mpr rfl,RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

theorem missing :
    FunctionSurface.read initial empty tag = some .undef ∧ callable empty = false ∧
    instanceOps.Applied initial (.object localFn) (.object empty) (.typeError,initial) :=
  ⟨rfl,rfl,RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionMembership

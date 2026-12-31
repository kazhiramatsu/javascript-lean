import Test262FunctionMembershipLoopsLegacy

/-! A callable without the well-known symbol falls back to the ordinary algorithm. Installing a method on its current prototype changes the lookup. Resetting the function's prototype restores the inherited built-in. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

def hooked := installed linked 10 (FunctionHeritage.instanceProto localFn) true overrideFn
def reset := hooked.setNode 19 (bObject 1)

def eligible (i : ObjectId) := callable i || decide (i = 19)
def ordinaryOps := ordinary eligible

def invoke (h : Store) (f self : ObjectId) (arg : V) : Option (Outcome Unit Bool) :=
  if f = overrideFn then some (.normal true,h)
  else if f = method then HasInstance.run ordinaryOps h (.object self) arg else none

def route : RelationOrder.InstanceOps Unit :=
  {hooks method ordinaryOps with invoke := invoke}

def OutcomeAt (h : Store) (b : Bool) :=
  route.Applied h (num 1) (.object 19) (.normal b,h)

theorem installation :
    Defined linked 10 true overrideFn hooked ∧
    Prototypes.Change.Applied 0 .object hooked (.object 19) (.object 1) (.normal (.object 19),reset) :=
  ⟨by rfl',Prototypes.Change.applied (by rfl')⟩

theorem routes :
    FunctionSurface.read linked 19 tag = some .undef ∧
    Picked hooked 19 tag overrideFn ∧ Picked reset 19 tag method ∧
    OutcomeAt linked false ∧ OutcomeAt hooked true ∧ OutcomeAt reset false :=
  ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    RelationOrder.InstanceOps.run_iff.mp (by rfl'),
    RelationOrder.InstanceOps.run_iff.mp (by rfl'),
    RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionMembershipLoops

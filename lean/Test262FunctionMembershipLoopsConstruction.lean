import Test262FunctionMembershipLoopsEpochs

/-! The test constructor writes an own field on the new receiver. Each invocation uses a fresh local projection discarded on returning the boolean. -/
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

def simple := installed FunctionMembership.initial localFn
  (FunctionHeritage.constructorObject 10) true overrideFn
def beforeX := (simple.allocate {prototype := some 10}).2
def afterX := (simple.allocate {prototype := some 10,properties := [own "x" (num 1)]}).2

def assignX : FunctionNew.Base.Body Unit := fun i h => do
  let (true,t) ← FunctionSurface.write h i (key "x") (num 1) | none
  return (.normal .undef,t)

def constantRoute (answer : Bool) : RelationOrder.InstanceOps Unit :=
  {FunctionMembership.instanceOps with invoke := fun h f self _ =>
    if f = overrideFn ∧ self = localFn then some (.normal answer,h) else none}

def Built :=
  Set FunctionSurface.call beforeX 16 (key "x") (num 1) (.object 16) 4 (.normal true,afterX) ∧
  FunctionNew.Base.Constructed FunctionSurface.call assignX 0 localFn 4 simple
    (.normal (.object 16),afterX)

def ChecksX :=
  Picked afterX localFn tag overrideFn ∧
  (constantRoute false).Applied afterX (.object 16) (.object localFn) (.normal false,afterX)

theorem setup :
    Defined FunctionMembership.initial localFn true overrideFn simple ∧ Built ∧ ChecksX :=
  ⟨by rfl',⟨set_iff.mpr (by rfl'),FunctionNew.Base.construct_iff.mp (by rfl')⟩,
    get_iff.mpr rfl,RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

end JsProof.Test262.FunctionMembershipLoops

import Test262FunctionMembershipLoopsShort

/-! Track four distinct function identities, the left-hand operand and four separate arrow methods. The non-writable definitions use the default descriptor attributes. -/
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

def pristine : Store := ⟨[{},FunctionMembership.fp,fn,fn,fn,fn,fn,fn,fn,fn,fn,fn,
  Arrays.build (some 0) 0 [],fn,fn],()⟩
def first := installed pristine 3 fn false 8
def second := installed first 4 fn false 9
def third := installed second 5 fn false 10
def fourth := installed third 6 fn false 11

def Filled :=
  Defined pristine 3 false 8 first ∧ Defined first 4 false 9 second ∧
  Defined second 5 false 10 third ∧ Defined third 6 false 11 fourth

theorem filled : Filled := ⟨by rfl',by rfl',by rfl',by rfl'⟩

def callableGroup (i : Nat) := decide (1 ≤ i ∧ i ≤ 14 ∧ i ≠ 12)

def groupRoute : RelationOrder.InstanceOps Unit :=
  {hooks method (ordinary callableGroup) with invoke := fun h f self arg =>
    if f = self+5 ∧ arg = (Value.object 7) then some (.normal true,h) else none}

def members : List V := [.object 3,.object 4,.object 5,.object 6]
def listNode := ArrayJoin.Dense.array id members
def four := (fourth.allocate listNode).2

def Match (i : Nat) (answer : Bool) :=
  Picked four i tag (i+5) ∧
  groupRoute.Applied four (.object 7) (.object i) (.normal answer,four)

end JsProof.Test262.FunctionMembershipLoops

import Test262RelationOrderRules
import Test262FunctionNewConstruct
import Test262SymbolIdentity
import ObjectFunctionSurface

/-! The inherited @@hasInstance method calls OrdinaryHasInstance with the original function receiver. Keep ordinary lookup, bound dispatch and the user-defined symbol call distinct. -/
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

def tag : Key := .symbol Symbols.Constant.hasInstance.id

def readAt (h : Store) (i : ObjectId) (k : Key) :=
  Objects.get FunctionSurface.call h i k (.object i) 4

def ordinary (callable : ObjectId → Bool) : HasInstance.Ops Unit where
  callable _ i := callable i
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := readAt h i (key "prototype")
  walk := HasInstance.ordinaryWalk

def hooks (method : ObjectId) (ops : HasInstance.Ops Unit) : RelationOrder.InstanceOps Unit where
  ordinary := ops
  handler h i := readAt h i tag
  invoke h fn self arg :=
    if fn == method then HasInstance.run ops h (.object self) arg else none

def project (h : Store) (i : ObjectId) (k : Key) : Option ObjectId := do
  let .object j ← FunctionSurface.read h i k | none
  return j

def Picked (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) :=
  Get FunctionSurface.call h i k (.object i) 4 (.normal (.object j),h)

theorem picked {h i k j} (hit : project h i k = some j) : Picked h i k j := by
  unfold project at hit
  obtain ⟨x,get,end_⟩ := unpack hit
  cases x <;> cases end_
  exact FunctionSurface.read_get get

def put (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) : Option Store := do
  let (true,t) ← FunctionSurface.write h i k (.object j) | none
  return t

def Written (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) (t : Store) :=
  Set FunctionSurface.call h i k (.object j) (.object i) 4 (.normal true,t)

theorem written {h i k j t} (hit : put h i k j = some t) : Written h i k j t := by
  unfold put at hit
  obtain ⟨⟨b,u⟩,set,end_⟩ := unpack hit
  cases b <;> cases end_
  exact FunctionSurface.written set

end JsProof.Test262.FunctionHeritage

import Test262FunctionNameMethodSite

/-! Slot zero represents the observed receiver. The unobserved partner
in a class pair is slot eleven. The prototype is selected by [[Get]]
on the constructor rather than the test's expected name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

open FunctionNameProperty (install store)

def markerKey := key "prototype"
def consKey := key "constructor"
def ctor (proto : ObjectId) : Object :=
  {properties:=[(markerKey,.data (.object proto) false false false)]}
def protoObj (i : ObjectId) : Object :=
  {properties:=[(consKey,.data (.object i) true false true)]}

def Placement.owner : Placement → Object
  | .object => {}
  | .prototype => protoObj 11
  | .staticSide => ctor 11

def Placement.reserve : Placement → Object
  | .object => {}
  | .prototype => ctor 0
  | .staticSide => protoObj 0

def Plan.target (r : Render) (p : Plan) := install r p.access methods p.place.owner

def heap (r : Render) (p : Plan) :=
  ((store (p.target r) (p.fields r)).allocate p.place.reserve).2

def Address (r : Render) (p : Plan) :=
  let h := heap r p
  h.node 0 = some (p.target r) ∧
    match p.place with
    | .object => True
    | .prototype => Get FunctionSurface.call h 11 markerKey (.object 11) 1
        (.normal (.object 0),h)
    | .staticSide => Get FunctionSurface.call h 11 consKey (.object 11) 1
        (.normal (.object 0),h)

theorem selected (r : Render) (p : Plan) : Address r p := by
  obtain ⟨place,m⟩ := p
  cases place
  · exact ⟨rfl,True.intro⟩
  · exact ⟨rfl,get_iff.mpr rfl⟩
  · exact ⟨rfl,get_iff.mpr rfl⟩

theorem method_slot (r : Render) (p : Plan) (k : Name) :
    (heap r p).node k.id = some (p.fields r k) :=
  Heap.allocate_preserves (FunctionNameProperty.slot ..) _

end JsProof.Test262.FunctionNameMethod

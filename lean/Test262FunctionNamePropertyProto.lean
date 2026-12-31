import Test262FunctionNamePropertySpelling
import ObjectLineage

/-! The non-computed __proto__ initializer bypasses NamedEvaluation.
It installs the anonymous function as the literal's prototype. The
subsequent legacy getter observes the receiver's own [[Prototype]]. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def protoValue : Form := ⟨.regular,none⟩
def legacy : Key := Prototypes.legacyKey
def protoHeap (parent : ObjectId) : FunctionSurface.Store :=
  ⟨[{prototype:=some parent},
    {protoValue.metadata.slots [] .data with prototype:=some 2},
    {prototype:=some 3},
    {properties:=[(legacy,.accessor (some 4) (some 5) false true)]},
    {prototype:=some 2},{prototype:=some 2}],()⟩

def readPrototype : Calls Unit := fun fn receiver args h =>
  match fn,receiver,args with
  | 4,.object i,[] => (Lineage.direct h i).getD (.typeError,h)
  | _,_,_ => (.typeError,h)

def LegacyPost :=
  Created protoValue [] ∧
  Prototypes.Modified (protoHeap 3) 0 (some 1) (.normal true,protoHeap 1) ∧
  ((protoHeap 1).node 0).bind (fun o => o.own legacy) = none ∧
  Get readPrototype (protoHeap 1) 0 legacy (.object 0) 4
    (.normal (.object 1),protoHeap 1) ∧
  Get readPrototype (protoHeap 1) 1 (key "name") (.object 1) 1
    (.normal (.primitive (.text [])),protoHeap 1)

theorem legacy_post : LegacyPost :=
  ⟨created ..,Prototypes.set_sound rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.FunctionNameProperty

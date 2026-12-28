import Test262DescriptorReceiver
import ObjectBoundProperties

/-! Unmodified Boolean, RegExp, Function and Object prototype links.
The namespace aliases keep Math and JSON separate from Script variables.
No probe may read a built-in or synthetic binding as an ordinary key. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeObservation
open Objects
open DescriptorScripts (Statement Store bindName localName)
open DescriptorReceiver (functionPrototype functionSource functionTarget)
open DescriptorView (Family)
open Assignments (ascii)

def math := "InternalMathRef"
def json := "InternalJSONRef"
def flag := "InternalProbeFlag"

def namespaceRef (x : String) := x == math || x == json

def internalName (x : String) := namespaceRef x || x == flag

def realm : Store :=
  let h := bindName DescriptorReceiver.realm math (.object DescriptorView.mathId)
  bindName h json (.object DescriptorView.jsonId)

theorem references :
    DescriptorScripts.lookup realm math = some (.object DescriptorView.mathId) ∧
    DescriptorScripts.lookup realm json = some (.object DescriptorView.jsonId) ∧
    DescriptorView.mathId ≠ DescriptorView.jsonId := ⟨rfl,rfl,by decide⟩

theorem available : localName math = true ∧ localName json = true ∧ localName flag = true :=
  ⟨rfl,rfl,rfl⟩

theorem links :
    DescriptorReceiver.Ready realm ∧
    DescriptorView.Ready realm .regexp ∧ DescriptorView.Ready realm .boolean ∧
    realm.node functionPrototype = some DescriptorScripts.normalObject :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

def fresh (key : Values.Text) :=
  DescriptorView.visible key && !DescriptorView.descriptorName key &&
  ![math,json,flag,"lastIndex","length","name","bind"].any (fun x => key == ascii x)

theorem omitted :
    fresh (ascii "lastIndex") = false ∧ fresh (ascii "hasIndices") = false ∧
    fresh (ascii "bind") = false ∧ fresh (ascii "name") = false ∧
    fresh (ascii "length") = false ∧ fresh (ascii "value") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Item where
  | regular (s : Statement)
  | bound (dest target : String)
  deriving Lean.ToExpr, Repr

end JsProof.Test262.PrototypeObservation

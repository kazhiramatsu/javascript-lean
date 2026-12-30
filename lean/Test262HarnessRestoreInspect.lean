import Test262HarnessRestoreTrial

/-!
Read the property only after restoration. Each subsequent descriptor
inspection allocates a separate own-property snapshot. The two method
comparisons use SameValue against references from the literal, without
calling either function through the snapshot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)

def sameField (t : Frame) (desc : ObjectId) (k : Key) : Option Frame := do
  let (.normal (.object fresh),h) ← DescriptorScripts.snapshot t.h (.object t.id)
    (asValue t.name) | none
  let (actual,h) ← readKey h fresh k
  let (expected,h) ← readKey h desc k
  guard (Test262.Properties.same actual expected)
  return {t with h}

def SameField (t : Frame) (desc : ObjectId) (k : Key) (out : Frame) :=
  ∃ fresh a actual b expected, DescriptorScripts.snapshot t.h (.object t.id)
    (asValue t.name) = some (.normal (.object fresh),a) ∧
    readKey a fresh k = some (actual,b) ∧ readKey b desc k = some (expected,out.h) ∧
    Test262.Properties.same actual expected = true ∧ out.id = t.id ∧ out.name = t.name

theorem field_sound {t desc k u} (ok : sameField t desc k = some u) :
    SameField t desc k u := by
  unfold sameField at ok
  obtain ⟨⟨r,a⟩,hit,rest⟩ := unpack ok
  cases r <;> try cases rest
  rename_i v
  cases v <;> try cases rest
  obtain ⟨⟨actual,b⟩,left,next⟩ := unpack rest
  obtain ⟨⟨expected,c⟩,right,last⟩ := unpack next
  obtain ⟨_,yes,eq⟩ := unpack last
  cases eq
  exact ⟨_,a,actual,b,expected,hit,left,right,guarded yes,rfl,rfl⟩

def inspect (t : Frame) (desc : ObjectId) (want : Nat) (methods : Bool) : Option Frame := do
  let (v,h) ← readKey t.h t.id t.name
  guard (Test262.Properties.same v (number want))
  let s := {t with h}
  if methods then
    let a ← sameField s desc (key "get")
    sameField a desc (key "set")
  else return s

def Inspected (t : Frame) (desc : ObjectId) (want : Nat) (methods : Bool) (u : Frame) : Prop :=
  ∃ v h, readKey t.h t.id t.name = some (v,h) ∧ Test262.Properties.same v (number want) = true ∧
    (if methods then ∃ a, SameField {t with h} desc (key "get") a ∧ SameField a desc (key "set") u
     else {t with h} = u)

theorem inspected {t desc want methods u} (ok : inspect t desc want methods = some u) :
    Inspected t desc want methods u := by
  unfold inspect at ok
  obtain ⟨⟨v,h⟩,read,rest⟩ := unpack ok
  obtain ⟨_,test,last⟩ := unpack rest
  refine ⟨v,h,read,guarded test,?_⟩
  cases methods with
  | false => exact Option.some.inj last
  | true =>
    obtain ⟨a,first,second⟩ := unpack last
    exact ⟨a,field_sound first,field_sound second⟩

end JsProof.Test262.HarnessRestore

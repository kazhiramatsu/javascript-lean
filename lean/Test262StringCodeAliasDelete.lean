import Test262StringCodeAliasRealm
import ObjectDelete

/-! The projected fresh Script var is the unique observable lexical
name. Deleting String[m] removes the configurable data property and
leaves both the saved function binding and the function object intact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.StringCodeAlias
open Objects
open StringCodes (Method)
open PrimitiveHome (key)
open StringScripts (World getter)

def saved (m : Method) (name : String) : World :=
  StringCalls.remember name (.object m.id) initial

theorem remembered (m : Method) (name : String) :
    (saved m name).extra.read name = some (.object m.id) := by
  change (do
    let b ← ([StringScripts.Binding.mk name (.object m.id) false].find? (fun x => x.name == name))
    if b.counter then
      guard ((saved m name).extra.count name ≤ 9007199254740991)
      return .primitive (.number (.ofNat ((saved m name).extra.count name)))
    return b.value) = some (.object m.id)
  rw [List.find?_cons, show (name == name) = true from decide_eq_true rfl]
  rfl

def after (m : Method) (name : String) : World :=
  let h := saved m name
  let owner := (h.node 35).getD {}
  h.setNode 35 (owner.erase (key m.name))

theorem removed (m : Method) (name : String) :
    Deletion.Removed (saved m name) 35 (key m.name) (.normal true,after m name) := by
  apply Deletion.remove_iff.mp
  cases m <;> rfl

theorem strict_success (m : Method) (name : String) (strict : Bool) :
    (Deletion.remove (saved m name) 35 (key m.name)).map (Deletion.enforce strict) =
      some (.normal true,after m name) := by
  rw [Deletion.remove_iff.mpr (removed m name)]
  rfl

def Saved (m : Method) (name : String) :=
  picked m ∧
  Get getter (saved m name) 34 (key "String") (.object 34) 3 (.normal (.object 35),saved m name) ∧
  Deletion.Removed (saved m name) 35 (key m.name) (.normal true,after m name) ∧
  (∃ o, (after m name).node 35 = some o ∧ o.own (key m.name) = none) ∧
  (after m name).extra.read name = some (.object m.id) ∧
  (after m name).node m.id = initial.node m.id

theorem saved_value (m : Method) (name : String) : Saved m name := by
  have step := removed m name
  have frame := step.frame (other:=m.id) (by cases m <;> decide)
  obtain ⟨_,o,_,slot,gone,_⟩ := step.gone
  have extra : (after m name).extra = (saved m name).extra := frame.2
  exact ⟨linked m,get_iff.mpr rfl,step,⟨o,slot,gone⟩,by rw [extra];exact remembered m name,frame.1⟩

end JsProof.Test262.StringCodeAlias

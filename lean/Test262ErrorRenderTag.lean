import Test262ErrorRenderInstance

/-!
Replacing the inherited method changes dynamic dispatch but not the instances' ErrorData. A prototype carrying a null @@toStringTag still has no ErrorData and therefore falls back to the ordinary Object tag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

def blank : Input := ⟨none,none⟩
def first : Store := blank.fresh
def replacedPrototype := errorPrototype.put toStringKey (.data (.object 3) true false true)
def changed := first.setNode 1 replacedPrototype
def second : Store := (allocate changed none).2

def RenderedTwice (construct : Bool) (s t : Text) :=
  ∀ op call, create call initial construct none = some (5,first) ∧
    Get call first 5 toStringKey (.object 5) 2 (.normal (.object 2),first) ∧
    ErrorText.invoke op call first (.object 5) = some (.normal (text s),first) ∧
    Get call first 0 toStringKey (.object 0) 1 (.normal (.object 3),first) ∧
    Set call first 1 toStringKey (.object 3) (.object 1) 1 (.normal true,changed) ∧
    create call changed construct none = some (6,second) ∧
    changed.node 6 = none ∧ ownsData second 5 = true ∧ ownsData second 6 = true ∧
    Get call second 6 toStringKey (.object 6) 2 (.normal (.object 3),second) ∧
    Tagging.Describes (tags call) second (.object 6) (.normal (text t),second)

theorem switched (construct : Bool) :
    RenderedTwice construct defaultName (ascii "[object Error]") := by
  intro op call
  have source : first.node 1 = some errorPrototype := rfl
  have old : errorPrototype.own toStringKey = some (.data (.object 2) true false true) := rfl
  have replacement : Get call first 0 toStringKey (.object 0) 1 (.normal (.object 3),first) :=
    ⟨_,.own (o:=objectPrototype) rfl (Object.own_put _ _ _),.data⟩
  have read : Get call second 6 toStringKey (.object 6) 2 (.normal (.object 3),second) :=
    ⟨_,.parent (o:=make 1 none) rfl rfl rfl
      (.own (o:=replacedPrototype) rfl (Object.own_put _ _ _)),.data⟩
  exact ⟨same_allocation rfl call _ _,inherited blank call,normal blank rfl op call,
    replacement,⟨_,.own source old,.data (.replace source old)⟩,
    same_allocation rfl call _ _,rfl,rfl,rfl,read,Tagging.sound rfl⟩

def nullTag := Descriptor.data (.primitive .null) false false false
def fields : Objects.Properties.Fields := {value := some (.primitive .null)}
def tagged := initial.setNode 1 (errorPrototype.put Tagging.tagKey nullTag)

theorem no_error_data (call : Calls (List ObjectId)) :
    errorPrototype.own Tagging.tagKey = none ∧
    Objects.Properties.Allowed errorPrototype.extensible (errorPrototype.own Tagging.tagKey) fields nullTag ∧
    ownsData tagged 1 = false ∧
    Get call tagged 1 Tagging.tagKey (.object 1) 1 (.normal (.primitive .null),tagged) ∧
    Tagging.Describes (tags call) tagged (.object 1)
      (.normal (text (ascii "[object Object]")),tagged) :=
  ⟨rfl,Objects.Properties.validate_iff.mp rfl,rfl,
    ⟨_,.own (o:=errorPrototype.put Tagging.tagKey nullTag) rfl (Object.own_put _ _ _),.data⟩,
    Tagging.sound rfl⟩

end JsProof.Test262.ErrorRender

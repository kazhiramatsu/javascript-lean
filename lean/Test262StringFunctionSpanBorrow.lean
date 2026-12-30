import Test262StringFunctionSpanRealm

/-! The outer method is selected before argument evaluation. Calling
Function() is allowed only for empty parameters and an empty body. The
slice branch then looks the same method up on the newly allocated
callable. No dynamically constructed function body is ever executed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

open StringReplaceConstruct (construct Created created)
open Objects.DynamicFunction (Source)

def permit (src : Source) := decide (src.parameters = [] ∧ src.body = [])

theorem permit_iff : permit src = true ↔ src.parameters = [] ∧ src.body = [] :=
  decide_eq_true_iff

def generated (m : Segment) := (before m).nodes.length
def heap (m : Segment) := (StringReplaceConstruct.allocate (before m)).2

theorem constructed (m : Segment) :
    Created permit (before m) none .empty (generated m) (heap m) := by
  cases m <;> exact created rfl

theorem inner_selected : Callee .slice (heap .slice) (generated .slice) :=
  get_iff.mpr rfl

def Prepared (m : Segment) (id : String) :=
  Hoisted m id ∧ Installed m ∧ RegExpMatch.Resolved (installed m) (ownerReads m) ∧
    Written (installed m) functionPrototype (key (method m)) spanId ∧
    Callee m (before m) fn ∧ Created permit (before m) none .empty (generated m) (heap m)

theorem prepared {id : String} (ok : free m id = true) : Prepared m id :=
  ⟨hoisted ok,installation m,(borrowed m).1,(borrowed m).2.1,(borrowed m).2.2,constructed m⟩

end JsProof.Test262.StringFunctionSpan

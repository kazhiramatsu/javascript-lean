import ObjectRegExpWholeExec
import Test262RegExpClassCapture
import Test262StringCodes

/-! A fresh global binding and the intrinsic fromCodePoint method.
The call walks its entire list of Number arguments before the global
write. Each unit or pair is obtained by the string constructor rules. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpSpaceProbe
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpLiveCursor (place Placed placed safe)
open RegExpSteps (ops)
open RegExpSetSite (Literal createRx entered Entered)
open RegExpClassCapture (invoke invoked Invoked)
open RegExpCore (Class AnswerId)

def methodId := RegExpModifier.initial.heap.nodes.length
def stringId := methodId + 1
def methodKey := key "fromCodePoint"
def global :=
  ((RegExpModifier.initial.heap.node globalId).getD {}).put (key "String") (BoxedBrand.link stringId)
def initial : World :=
  let h := RegExpModifier.initial.heap.setNode globalId global
  let t := (h.allocate (proto functionPrototype)).2
  (t.allocate (proto functionPrototype [(methodKey,BoxedBrand.link methodId)])).2

def path : List Lookup :=
  [⟨globalId,key "String",.object stringId⟩,⟨stringId,methodKey,.object methodId⟩]

theorem installed : Resolved initial path ∧ StringCodes.Method.points.listed :=
  ⟨resolved rfl,StringCodes.listed _⟩

def actual (c : Nat) : Objects.Value := .primitive (.number (.ofNat c))

def setup (name : String) (args : List Nat) : Option (Text × World) := do
  let h ← GlobalVar.introduce globalId initial (key name)
  if resolve h path then
    let (.text s,t) ← StringCodes.walk ops.strings .points h [] (args.map actual) | none
    return (s,← place t name (.primitive (.text s)))
  else none

def Setup (name : String) (args : List Nat) (s : Text) (u : World) :=
  ∃ h t, (∀ strict, GlobalVar.Introduced globalId strict initial (key name) h) ∧
    Resolved h path ∧ StringCodes.Method.points.listed ∧
    StringCodes.Walk ops.strings .points h [] (args.map actual) (.text s,t) ∧
    Placed t name (.primitive (.text s)) u

theorem prepared (ok : setup n xs = some (s,u)) : Setup n xs s u := by
  obtain ⟨h,decl,next⟩ := Assign.bind_some_iff.mp ok
  split at next
  next found =>
    obtain ⟨⟨answer,t⟩,call,last⟩ := Assign.bind_some_iff.mp next
    cases answer with
    | text a =>
      obtain ⟨v,write,done⟩ := Assign.bind_some_iff.mp last
      cases done
      exact ⟨h,t,GlobalVar.introduced decl,resolved found,installed.2,
        StringCodes.walk_iff.mp call,placed write⟩
    | _ => cases last
  next => cases next

end JsProof.Test262.RegExpSpaceProbe

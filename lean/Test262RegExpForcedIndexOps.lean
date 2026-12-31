import Test262RegExpForcedIndexBody

/-! Protocol execution uses RegExpExec, the actual valueOf resolution on
the assigned object, ToLength, AdvanceStringIndex, strict Set and the
ordinary renderer. The exec budget is enough for one hit and one miss. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)
open RegExpClosures (localVar write)
open StringScripts (getter)
open RegExpExecArguments (Saw read saw)
open RegExpSubstitution (applyCall Applied applied_iff)

def operations (x : Scene) (z : Number) : Objects.RegExpMatches.Ops State :=
  let core := library x.rx
  let strings := (StringFlags.ops x.rx.scope).strings
  {core with exec := {core.exec with strings := {strings with
    conversion := {strings.conversion with
      callable := fun _ v => decide (v = .object x.execId ∨ v = .object x.converter)
      call := invoke x z }}}}

theorem dispatched (ok : (operations x z).exec.strings.conversion.call h fn self args = some out) :
    Invoked x z h fn self args out := invoked ok

structure Data where
  matched : Text
  subject : Text
  replacement : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def Data.valid (d : Data) :=
  (Strings.allowed d.matched && Strings.allowed d.subject) &&
    (Strings.allowed d.replacement && Strings.allowed d.expected)

def apply (d : Data) (x : Scene) (z : Number) (h : World) :=
  applyCall (operations x z) h (.object x.rx.id) (text d.subject) (text d.replacement)

def run (d : Data) (z wanted : Number) : Option World := do
  guard d.valid
  let (x,h) ← setup d.matched
  let (.normal v,t) ← apply d x z h | none
  if decide (v = text d.expected) && (resolve t path &&
    (read t x.rx.id lastKey (.number wanted) && decide (localVar t latch = some (flag true))))
  then some t else none

structure Finished (d : Data) (z wanted : Number) (t : World) : Prop where
  inputs : Text.Representable d.matched ∧ Text.Representable d.subject ∧
    Text.Representable d.replacement ∧ Text.Representable d.expected
  execution : ∃ x h, Ready d.matched x h ∧
    Applied (operations x z) h (.object x.rx.id) (text d.subject) (text d.replacement)
      (.normal (text d.expected),t) ∧
    Saw t x.rx.id lastKey (.number wanted) ∧
    Resolved t path ∧ localVar t latch = some (flag true)

theorem finished (ok : run d z wanted = some t) : Finished d z wanted t := by
  obtain ⟨_,good,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,h⟩,built,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨answer,u⟩,result,last⟩ := Assign.bind_some_iff.mp more
  have valid : d.valid = true := by
    cases proof : d.valid with
    | false => rw [proof] at good; cases good
    | true => rfl
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨m,s⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨r,e⟩ := Bool.and_eq_true_iff.mp right
  refine ⟨⟨Strings.allowed_iff.mp m,Strings.allowed_iff.mp s,
    Strings.allowed_iff.mp r,Strings.allowed_iff.mp e⟩,x,h,ready built,?_⟩
  cases answer with
  | normal v =>
    change (if decide (v = text d.expected) && (resolve u path &&
      (read u x.rx.id lastKey (.number wanted) && decide (localVar u latch = some (flag true))))
      then some u else none) = _ at last
    split at last
    next yes =>
      cases last
      obtain ⟨hit,ok⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨refs,checked⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨endValue,used⟩ := Bool.and_eq_true_iff.mp checked
      have := of_decide_eq_true hit
      subst v
      exact ⟨applied_iff.mp result,saw endValue,resolved refs,of_decide_eq_true used⟩
    next => cases last
  | _ => cases last

end JsProof.Test262.RegExpForcedIndex

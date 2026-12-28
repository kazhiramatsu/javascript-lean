import Test262RegExpShadowResult

/-! Two entry paths for result observations. A literal uses inherited
intrinsic exec. The derived object uses the class method. The same
receiver, prototype chain and matcher then reach every replacement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Text)
open StringScripts (World)
open RegExpMatch (Lookup)
open RegExpTemplate (Frame Created text)
open StringMatchIterator (builtinExec)

inductive Source where
  | literal (rx : RegExpAlternative.Literal)
  | derived (code : Override)
  deriving Lean.ToExpr

structure Context where
  rx : Frame
  result : ObjectId
  code : Option Override

def Context.library (c : Context) :=
  match c.code with
  | none => RegExpTemplate.library c.rx
  | some p => custom p

def original (rx : RegExpAlternative.Literal) (s : Text) : Option (Context × World) := do
  let (x,h) ← RegExpTemplate.create true rx.source rx.flags initial
  if (Lookup.mk x.id RegExpExec.execKey (.object builtinExec)).check h then
    let (.normal (some i),t) ←
      RegExpNames.exec (RegExpTemplate.native x) x.slots h (.object x.id) (text s) | none
    return (⟨x,i,none⟩,t)
  none

def Original (rx : RegExpAlternative.Literal) (s : Text) (c : Context) (t : World) :=
  let ops := RegExpTemplate.native c.rx
  c.code = none ∧ ∃ h, Created true rx.source rx.flags initial c.rx h ∧
    (Lookup.mk c.rx.id RegExpExec.execKey (.object builtinExec)).Read h ∧
    Outcome.Follows (Strings.Coerced ops.strings h (text s) .string ops.strings.codec.asText)
      (fun input u => RegExpNames.Executed ops c.rx.pattern u c.rx.id input)
      (.normal (some c.result),t)

theorem original_exec (ok : original rx s = some (c,t)) : Original rx s c t := by
  obtain ⟨⟨x,h⟩,fresh,last⟩ := Assign.bind_some_iff.mp ok
  dsimp only at last
  split at last
  next found =>
    obtain ⟨_,seen,rest⟩ := Assign.bind_some_iff.mp last
    split at rest
    next =>
      cases rest
      exact ⟨rfl,h,RegExpTemplate.created fresh,Lookup.read found,
        (RegExpNames.exec_iff (RegExpTemplate.original x).1).mp seen⟩
    next => cases rest
  next => cases last

def start (s : Text) : Source → Option (Context × World)
  | .literal rx => original rx s
  | .derived p => do
    let (i,t) ← make p constructed
    return (⟨frame,i,some p⟩,t)

def Started (s : Text) (src : Source) (c : Context) (t : World) :=
  match src with
  | .literal rx => Original rx s c t
  | .derived p =>
    Class ∧ c.rx = frame ∧ c.code = some p ∧ Made p constructed c.result t ∧
    (custom p).exec.strings.conversion.call constructed (.object overrideId) (.object receiver)
      [text s] = some (Objects.Completion.normal (Objects.Value.object c.result),t)

theorem started (ok : start s src = some (c,t)) : Started s src c t := by
  cases src with
  | literal => exact original_exec ok
  | derived p =>
    rw [start] at ok
    obtain ⟨⟨i,u⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    refine ⟨classDefinition,rfl,rfl,made hit,?_⟩
    rw [custom,(RegExpCallback.dispatch ..).2,action,hit]
    rfl

end JsProof.Test262.RegExpShadow

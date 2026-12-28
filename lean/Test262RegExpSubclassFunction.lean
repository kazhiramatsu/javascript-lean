import Test262RegExpSubclassLog

/-! One local closure per call. Both the function body and the
string wrapper are resolved through the dynamic RegExp execution
path. A replacement returned by the function is literal text. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback
open Objects
open StringScripts (World)
open Values (Text)
open StringMatchIterator (builtinExec)
open RegExpSubclass (Methods Row Frame Rest rest packed library)
open RegExpTemplate (text)
open RegExpReplace (Material parameters)

def callback (b : Binding) : StringCallback.Callback :=
  fun h args => do return (.normal (text b.replacement),← record b h args)

def methods (thrown : Text) (b : Binding) : Methods :=
  ⟨thrown,(StringCallback.ops b.function (callback b)).strings⟩

def exec (thrown : Text) (x : Frame) (b : Binding) := (library (methods thrown b) x).exec

theorem callable (thrown : Text) (x : Frame) (b : Binding) (h : World) :
    (exec thrown x b).strings.conversion.callable h (.object b.function) = true :=
  (Bool.or_eq_true ..).mpr (.inr (StringCallback.callable _ _ _))

theorem invoked {b : Binding} (separate : b.function ≠ builtinExec) :
    (exec thrown x b).strings.conversion.call h (.object b.function) .undef args =
      callback b h args := by
  have no : Objects.Value.object b.function ≠ .object builtinExec := by
    intro eq;exact separate (Objects.Value.object.inj eq)
  change RegExpDynamic.invoke RegExpGlobalNamed.run (RegExpSubclass.native (methods thrown b) x)
    x.slots builtinExec h (.object b.function) .undef args = _
  unfold RegExpDynamic.invoke
  rw [ite_eq_right no]
  exact StringCallback.invoke _ _ _ _

theorem entry {b : Binding} {x : Frame} {m : Material} (separate : b.function ≠ builtinExec)
    (valid : Strings.allowed b.replacement = true)
    (applied : RegExpReplace.Applied (exec thrown x b) s m (.object b.function) h (.normal out,t)) :
    out = b.replacement ∧ Recorded b h (parameters s m) t := by
  cases applied with
  | normal called converted =>
    change (exec thrown x b).strings.conversion.call h (.object b.function) .undef
      (parameters s m) = _ at called
    rw [invoked separate] at called
    obtain ⟨u,logged,done⟩ := Assign.bind_some_iff.mp called
    cases done
    have eq := (Strings.MatchCreation.primitive valid (exec thrown x b).strings _).symm.trans
      (Strings.coerce_iff.mpr converted)
    cases eq
    exact ⟨rfl,recorded logged⟩

theorem one_capture (s matched captured : Text) (position : Nat) :
    parameters s ⟨matched,position,[some captured],.undef⟩ =
      [text matched,text captured,StringCallbackLog.number position,text s] := rfl

def reset (h : World) : World := {RegExpSubclass.reset h with extra.issued := 0}

structure Setup where
  binding : Binding
  boxed : ObjectId
  heap : World

def prepare (strict : Bool) (r : Row) (h : World) : Option Setup := do
  let (k,u) := h.allocate RegExpSubclass.fn
  if k ≠ builtinExec ∧ RegExpMatch.resolve u stringPath = true then
    let (i,v) ← StringCallbackLog.wrapper u r.subject
    let (j,t) ← rest (reset v) []
    return ⟨⟨strict,j,k,r.replacement⟩,i,t⟩
  else none

structure Prepared (strict : Bool) (r : Row) (h : World) (env : Setup) : Prop where
  separate : env.binding.function ≠ builtinExec
  closure : h.node env.binding.function = none ∧ env.binding.strict = strict ∧
    env.binding.replacement = r.replacement
  boxed : ∃ t v, h.allocate RegExpSubclass.fn = (env.binding.function,t) ∧
    RegExpMatch.Resolved t stringPath ∧
    StringCallbackLog.Wrapped t r.subject env.boxed v ∧ Rest (reset v) [] env.binding.log env.heap

theorem prepared (ok : prepare strict r h = some env) : Prepared strict r h env := by
  unfold prepare at ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨⟨_,_⟩,wrapped,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,made,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact ⟨good.1,⟨h.allocate_fresh RegExpSubclass.fn,rfl,rfl⟩,_,_,rfl,
      RegExpMatch.resolved good.2,StringCallbackLog.wrapped wrapped,packed made⟩
  next => cases ok

end JsProof.Test262.RegExpSubclassCallback

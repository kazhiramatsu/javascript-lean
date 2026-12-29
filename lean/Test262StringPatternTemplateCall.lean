import Test262StringPatternTemplateValue

/-! The operation is parameterized by the regular expression calls.
This permits checked callbacks as well as primitive templates. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternReplace
open Objects
open StringScripts (State World)
open RegExpProtocol (Instance)
open Values (Text)

abbrev Ops := Objects.RegExpMatches.Ops State

def invoke (ops : Ops) (r : Instance) (h : World) (s : Text) (value : Objects.Value) :
    Option (Text × World) := do
  guard ((hook r).check h)
  let (.normal (.primitive (.text out)),t) ←
    RegExpSubstitution.applyCall ops h (.object r.context.id) (text s) value | none
  return (out,t)

def Invoked (ops : Ops) (r : Instance) (h : World) (s : Text) (value : Objects.Value)
    (out : Text) (t : World) :=
  Strings.nullish (text s) = false ∧ (hook r).Read h ∧
    RegExpSubstitution.Applied ops h (.object r.context.id) (text s) value (.normal (text out),t)

theorem invoked (ok : invoke ops r h s value = some (out,t)) :
    Invoked ops r h s value out t := by
  obtain ⟨_,seen,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next =>
    cases done
    exact ⟨nonnull _,RegExpMatch.Lookup.read (GeneratorMeta.guarded seen),
      RegExpSubstitution.applied_iff.mp call⟩
  next => cases done

end JsProof.Test262.StringPatternReplace

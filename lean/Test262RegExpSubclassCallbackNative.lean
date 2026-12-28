import Test262RegExpSubclassCallbackRoute

/-! Keep replacement preparation, result collection and functional
replacement as separate kernel reductions. Retain the canonical flags
read from the receiver, even if the input used a different order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback.Phases
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpTemplate (text)
open RegExpReplace (Results)
abbrev Library := Objects.RegExpMatches.Ops State

def ready (ops : Library) (i a b : ObjectId) (h : World) : Option (Text × Text × World) := do
  let (.normal s,u) ← Strings.toText ops.exec.strings h (.object a) | none
  if RegExpReplace.callable ops u (.object b) then
    let (.normal flag,v) ← RegExpFlags.access ops.exec.getter ops.flagsGetter ops.exec.fuel
      u i Strings.Protocol.flags | none
    let (.normal f,t) ← Strings.toText ops.exec.strings v flag | none
    return (s,f,t)
  else none

def collect (ops : Library) (i : ObjectId) (s f : Text) :=
  RegExpReplace.scan ops.exec (Objects.RegExpMatches.request i s f) (ops.budget s)

def paint (ops : Library) (b : ObjectId) (s : Text) :=
  RegExpReplace.finish
    (RegExpReplace.render ops.exec RegExpReplace.unboxed RegExpSubstitution.budget)
    (.function (.object b)) s

theorem assembled {ops : Library} {i a b : ObjectId}
    (issued : ready ops i a b h = some (s,f,u))
    (scanned : collect ops i s f u = some (.normal ids,v))
    (drawn : paint ops b s ids v = some (.normal (text result),t)) :
    RegExpSubstitution.applyCall ops h (.object i) (.object a) (.object b) =
      some (.normal (text result),t) := by
  obtain ⟨_,subject,more⟩ := Assign.bind_some_iff.mp issued
  split at more
  next sub before =>
    split at more
    next callable =>
      obtain ⟨_,lookup,more⟩ := Assign.bind_some_iff.mp more
      split at more
      next =>
        obtain ⟨_,converted,done⟩ := Assign.bind_some_iff.mp more
        split at done
        next =>
          cases done
          apply RegExpSubstitution.applied_iff.mpr
          apply Outcome.Follows.normal (Strings.coerce_iff.mp subject)
          refine Outcome.Follows.normal (a := .function (.object b)) (t := before)
            (RegExpReplace.prepare_iff.mp ?_) ?_
          · rw [RegExpReplace.prepare,ite_eq_left callable]
          exact Outcome.Follows.normal (RegExpFlags.access_iff.mp lookup)
            (Outcome.Follows.normal (Strings.coerce_iff.mp converted)
              (Outcome.Follows.normal (RegExpReplace.scan_iff.mp scanned) (RegExpReplace.finish_iff.mp drawn)))
        next => cases done
      next => cases more
    next => cases more
  next => cases more

end JsProof.Test262.RegExpSubclassCallback.Phases

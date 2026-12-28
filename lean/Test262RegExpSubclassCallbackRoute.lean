import Test262RegExpSubclassCallbackSplit

/-! The specialized normal path retains the original property
reads, flags checks, rest arguments and super receiver. No callback
is run until the scan has finished. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback.Phases
open Objects
open Values (Text)
open StringScripts (World)
open RegExpSubclass (Methods Frame request protocol overrideId library callee tick)
open RegExpTemplate (site text)
open Strings.Protocol (getV)

def route (m : Methods) (x : Frame) (a b : ObjectId) (h : World) : Option World := do
  let ops := protocol m x
  let t ← StringTrim.locate (site true) h (.object a)
  let (.normal true,v) ← ops.strings.isRegExp t (.object x.id) | none
  let (.normal flags,w) ← ops.strings.conversion.get v x.id Strings.Protocol.flags | none
  if !Strings.nullish flags then
    let (.normal s,y) ← Strings.toText ops.strings w flags | none
    if s.contains 103 then
      let (.normal f,z) ← getV ops y (request x (.object a) (.object b)) | none
      if f = .object overrideId then callee z x.id [.object a,.object b] else none
    else none
  else none

theorem forward {m : Methods} {x : Frame} {a b : ObjectId}
    (began : route m x a b h = some u)
    (ok : RegExpSubstitution.applyCall (library m x) u (.object x.id) (.object a) (.object b) =
      some (.normal (text s),t)) :
    RegExpSubclass.invoke m x (.object a) (.object b) h = some (s,tick t) := by
  unfold route at began
  dsimp only at began
  obtain ⟨v,found,more⟩ := Assign.bind_some_iff.mp began
  obtain ⟨_,brand,more⟩ := Assign.bind_some_iff.mp more
  split at more
  next k =>
    obtain ⟨_,read,more⟩ := Assign.bind_some_iff.mp more
    split at more
    next flags z =>
      split at more
      next yes =>
        obtain ⟨_,converted,more⟩ := Assign.bind_some_iff.mp more
        split at more
        next f w =>
          split at more
          next global =>
            obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp more
            split at more
            next fn l =>
              split at more
              next same =>
                cases same
                have sent : RegExpSubclass.dispatch m x l (.object overrideId) (.object x.id)
                    [.object a,.object b] = some (.normal (text s),tick t) := by
                  rw [RegExpSubclass.dispatch,ite_eq_right (by decide),
                    ite_eq_left ⟨rfl,rfl⟩]
                  change RegExpSubclass.delegate m x l _ _ = _
                  rw [RegExpSubclass.delegate,more]
                  change Outcome.after _ _ = _
                  rw [ok]
                  rfl
                have applied : Strings.Protocol.run .es2025 (protocol m x)
                    (request x (.object a) (.object b)) v =
                    some (.normal (some (text s)),tick t) := by
                  apply Strings.Protocol.run_iff.mpr
                  change Strings.Protocol.Then _ _ _
                  apply Strings.Protocol.Then.normal brand
                  change Strings.Protocol.Then _ _ _
                  apply Strings.Protocol.Then.normal read
                  rw [Strings.Protocol.Rendered,ite_eq_right (by
                    intro isNull; rw [isNull] at yes;cases yes)]
                  apply Strings.Protocol.Then.normal converted
                  rw [Strings.Protocol.Inspected,ite_eq_left global]
                  apply Strings.Protocol.Then.normal method
                  exact Strings.Protocol.Invoked.called (ops := protocol m x)
                    (a := request x (.object a) (.object b)) (f := .object overrideId) (h := l)
                    (out := (.normal (text s),tick t)) rfl rfl sent
                rw [RegExpSubclass.invoke,found]
                dsimp only [bind,Option.bind]
                rw [applied]
                rfl
              next => cases more
            next => cases more
          next => cases more
        next => cases more
      next => cases more
    next => cases more
  next => cases more

end JsProof.Test262.RegExpSubclassCallback.Phases

import Test262RegExpSubclassCallbackNative

/-! Link each normal call to its original dynamic implementation. The
typed intermediate results transport the original row, flag text, match
identities, iterator cursor and all heap effects through the pipeline. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback.Phases
open Objects
open Values (Text)
open RegExpSubclass (Scene tick)
open RegExpReplace (Results)

abbrev Ready := Scene × Option (Request × Text × Text)
abbrev Found := Scene × Option (Request × Text × Results)

def lib (strict : Bool) (thrown : Text) (r : Request) :=
  RegExpSubclass.library (methods thrown (r.binding strict)) r.frame

def prepareCall (strict : Bool) (thrown : Text) : Start → Option Ready
  | (w,none) => some (w,none)
  | (w,some r) => do
    let h ← route (methods thrown (r.binding strict)) r.frame r.boxed r.fn w.heap
    let (s,f,u) ← ready (lib strict thrown r) r.ident r.boxed r.fn h
    return ({w with heap := u},some (r,s,f))

def gather (strict : Bool) (thrown : Text) : Ready → Option Found
  | (w,none) => some (w,none)
  | (w,some (r,s,f)) => do
    let (.normal ids,t) ← collect (lib strict thrown r) r.ident s f w.heap | none
    return ({w with heap := t},some (r,s,ids))

def render (strict : Bool) (thrown : Text) : Found → Option Result
  | (w,none) => some (w,none)
  | (w,some (r,s,ids)) => do
    let (.normal (.primitive (.text v)),t) ← paint (lib strict thrown r) r.fn s ids w.heap | none
    return ({w with heap := tick t},some (r,v))

theorem piped (first : prepareCall strict thrown a = some u)
    (second : gather strict thrown u = some v)
    (last : render strict thrown v = some b) :
    invokeStep strict thrown a = some b := by
  rcases a with ⟨w,_ | r⟩
  · cases first;cases second;exact last
  · rw [prepareCall] at first
    obtain ⟨_,start,more⟩ := Assign.bind_some_iff.mp first
    obtain ⟨⟨s,f,h⟩,sent,done⟩ := Assign.bind_some_iff.mp more
    cases done
    rw [gather] at second
    obtain ⟨_,search,more⟩ := Assign.bind_some_iff.mp second
    split at more
    next =>
      cases more
      rw [render] at last
      obtain ⟨_,out,done⟩ := Assign.bind_some_iff.mp last
      split at done
      next =>
        cases done
        have run := forward start (assembled sent search out)
        rw [invokeStep,run]
        rfl
      next => cases done
    next => cases more

end JsProof.Test262.RegExpSubclassCallback.Phases

import Test262RegExpReplaceCounterProtocol

/-! Preserve the state across the two replacements. Each final
cursor is an independent property observation, never an input to
the collector or callback execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpReplaceCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpGlobalUpdate (Site Prepared prepare prepared)
open RegExpClosures (localVar write)
open RegExpExec (lastKey)
open RegExpRecompile (number)

structure Program where
  input : Text
  first : Site
  template : Text
  before : Nat
  second : Site
  callback : Closure
  after : Nat
  deriving Lean.ToExpr

def initial := RegExpStrictReset.initial

def start (p : Program) : Option World := do
  let (x,h) ← prepare p.first initial
  let (r,t) ← RegExpTemplate.invoke ⟨false,p.input,p.template⟩ x h
  if Strings.allowed r && read t x.id lastKey (number p.before) then some t else none

def Started (p : Program) (t : World) :=
  ∃ x h r, Prepared p.first initial x h ∧
    RegExpTemplate.Called ⟨false,p.input,p.template⟩ x h r t ∧ Text.Representable r ∧
    Saw t x.id lastKey (number p.before)

theorem started (ok : start p = some t) : Started p t := by
  obtain ⟨⟨x,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,v⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
  change (if Strings.allowed r && read v x.id lastKey (number p.before)
    then some v else none) = some t at done
  split at done
  next yes =>
    cases done
    obtain ⟨allowed,post⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨x,h,r,prepared ready,RegExpTemplate.called hit,Strings.allowed_iff.mp allowed,saw post⟩
  next => cases done

def finish (p : Program) (t : World) : Option World := do
  let (x,h) ← prepare p.second t
  let (r,w) ← invoke x p.input p.callback h
  if Strings.allowed r && read w x.id lastKey (number p.after) then some w else none

def Finished (p : Program) (t w : World) :=
  ∃ x h r, Prepared p.second t x h ∧ Called x p.input p.callback h r w ∧
    Text.Representable r ∧ Saw w x.id lastKey (number p.after)

theorem finished (ok : finish p t = some w) : Finished p t w := by
  obtain ⟨⟨x,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,v⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
  change (if Strings.allowed r && read v x.id lastKey (number p.after)
    then some v else none) = some w at done
  split at done
  next yes =>
    cases done
    obtain ⟨allowed,post⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨x,h,r,prepared ready,called hit,Strings.allowed_iff.mp allowed,saw post⟩
  next => cases done

def check (p : Program) := ((start p).bind (finish p)).isSome
def Verified (p : Program) := ∃ t w, Started p t ∧ Finished p t w

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : (start p).bind (finish p) with
  | none => rw [hit] at ok; cases ok
  | some w =>
    obtain ⟨t,first,second⟩ := Assign.bind_some_iff.mp hit
    exact ⟨t,w,started first,finished second⟩

end JsProof.Test262.RegExpReplaceCounter

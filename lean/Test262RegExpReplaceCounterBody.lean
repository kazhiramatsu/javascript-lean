import Test262RegExpReplaceCounterIncrement

/-! The two argument expressions run left to right. Compare the old
values after both writes. A failed assertion has no successful
continuation and cannot be used to certify a replacement. -/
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
open StringScripts (getter)
open RegExpMatchReject (written)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional)

structure Closure where
  name : String
  initial : Nat
  result : Text
  deriving Lean.ToExpr

def declareCounter (c : Closure) (h : World) := write h c.name (num c.initial)

theorem initialized (c : Closure) (h : World) :
    localVar (declareCounter c h) c.name = some (num c.initial) :=
  RegExpClosures.read_back _ _ _

def body (i : ObjectId) (c : Closure) : Action := fun h _ _ => do
  let (left,u) ← increment (.cursor i) h
  let (right,t) ← increment (.variableName c.name) u
  if Harness.same left right then some (.normal (text c.result),t) else none

structure Compared (i : ObjectId) (c : Closure) (h t : World) : Prop where
  ordered : ∃ a u b, Updated (.cursor i) h a u ∧
    Updated (.variableName c.name) u b t ∧ Harness.same a b = true

theorem compared (ok : body i c h self args = some out) :
    ∃ t, Compared i c h t ∧ out = (.normal (text c.result),t) := by
  obtain ⟨⟨a,u⟩,left,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,t⟩,right,done⟩ := Assign.bind_some_iff.mp more
  change (if Harness.same a b then some (Objects.Completion.normal (text c.result),t) else none) = some out at done
  split at done
  next same =>
    cases done
    exact ⟨t,⟨a,u,b,updated left,updated right,same⟩,rfl⟩
  next => cases done

theorem Compared.writes (ok : Compared i c h t) :
    ∃ a b u raw v w next z, Harness.same a b = true ∧
      Get getter h i lastKey (.object i) 3 (.normal raw,v) ∧
      Objects.Set getter w i lastKey next (.object i) 3 (.normal true,u) ∧
      Update.adjust add .inc (.primitive a) = some next ∧
      localVar u c.name = some z ∧
      ∃ before after, Update.adjust add .inc (.primitive b) = some after ∧
        localVar t c.name = some after ∧ t = write before c.name after := by
  obtain ⟨a,u,b,cursor,counter,same⟩ := ok.ordered
  obtain ⟨raw,v,w,next,get,_,adj,set⟩ := same_reference cursor
  obtain ⟨z,y,before,after,read,_,step,put⟩ := same_reference counter
  obtain ⟨val,found,eq⟩ := Assign.bind_some_iff.mp read
  cases eq
  cases put
  exact ⟨a,b,u,raw,v,w,next,_,same,StringMutation.read_iff.mp get,written set,adj,
    found,before,after,step,RegExpClosures.read_back _ _ _,rfl⟩

def installed (x : Frame) (c : Closure) (fn : ObjectId) :=
  install (library x) fn (body x.id c)

theorem callback {x : Frame} (ok : functional (installed x c fn).exec s m (.object fn) h =
    some (.normal result,t)) :
    ∃ u, Compared x.id c h u ∧
      Strings.Coerced (installed x c fn).exec.strings u (text c.result) .string
        (installed x c fn).exec.strings.codec.asText (.normal result,t) := by
  have calls := (RegExpCallback.applies (library x) fn (body x.id c)).mp ok
  cases calls with
  | normal hit converted =>
    obtain ⟨u,done,eq⟩ := compared hit
    cases eq
    exact ⟨_,done,converted⟩

end JsProof.Test262.RegExpReplaceCounter

import Test262RegExpDuckSearchPrepare

/-! Symbol.search follows the inherited symbol method in both paths.
All cursor writes, SameValue guards, execution and restoration are
the existing RegExpQuery algorithm. A required abrupt completion must
be a TypeError and the observed object is the actual outer receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)

def invoke (x : Instance) (h : World) (s : Text) (fail : Bool) := do
  if (fail = true → RegExpStrictReset.kind.check h = true) ∧
      resolve h (searchPaths x.id) = true then
    let out ← Objects.RegExpQuery.run (dispatch x none) h (.object x.id) (.primitive (.text s))
    completed fail out
  else none

def Invoked (x : Instance) (h : World) (s : Text) (fail : Bool) (t : World) :=
  (fail = true → RegExpStrictReset.kind.Read h) ∧ Resolved h (searchPaths x.id) ∧
  ∃ out, Objects.RegExpQuery.Executed (dispatch x none) h (.object x.id)
    (.primitive (.text s)) out ∧ Completed fail out t

theorem invoked (ok : invoke x h s fail = some t) : Invoked x h s fail t := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact ⟨fun e => Lookup.read (yes.1 e),resolved yes.2,out,
      Objects.RegExpQuery.run_iff.mp hit,finished rest⟩
  next => cases ok

def observe (x : Instance) (v : Objects.Value) : Lookup := ⟨x.id,lastKey,v⟩

def execute (duck : Bool) (m : Scenario) (r : Row) : Option World := do
  let x ← construct false duck r.request
  let (v,h) ← prepare r x m
  let (b,u) ← branch x h m
  let t ← invoke x u r.input b
  if (observe x v).check t then some t else none

def Executed (duck : Bool) (m : Scenario) (r : Row) (t : World) :=
  ∃ x v h b u, Constructed false r.request duck x ∧ Ready r x m v h ∧
    Branch x h m b u ∧ Invoked x u r.input b t ∧ (observe x v).Read t

theorem executed (ok : execute duck m r = some t) : Executed duck m r t := by
  obtain ⟨x,c,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,h⟩,readyNow,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,u⟩,choice,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,ran,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next seen =>
    cases done
    exact ⟨x,v,h,b,u,constructed c,ready readyNow,taken choice,invoked ran,Lookup.read seen⟩
  next => cases done

def accepts (duck : Bool) (m : Scenario) (r : Row) := (execute duck m r).isSome

theorem accepted (ok : accepts duck m r = true) : ∃ t, Executed duck m r t := by
  unfold accepts at ok
  cases done : execute duck m r with
  | none => rw [done] at ok; cases ok
  | some t => exact ⟨t,executed done⟩

end JsProof.Test262.RegExpDuckSearch

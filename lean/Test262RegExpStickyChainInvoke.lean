import Test262RegExpStickyChainRealm

/-! Method dispatch and ToString. The two call forms share their live
RegExp identity. The Boolean from the statement-level test is discarded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpStickyChain
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpLiveCursor (Placed place placed result)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpTemplate (site)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal)
open Objects.Strings.Protocol (Input getV)

def slots (x : Context) : Objects.RegExpContext.Entry.Slots :=
  fun i => if x.id = i then some x.pattern.rule else none

def native (x : Context) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with getter := StringFlags.getter x.scope}

def library (x : Context) : Objects.RegExpMatches.Ops State where
  exec := Objects.RegExpContext.Entry.dispatch (native x) (slots x) builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun _ => 1

theorem intrinsic (lookup : RegExpExec.Read (library x).exec h x.id RegExpExec.execKey
    (.normal (.object builtinExec),h)) :
    RegExpExec.Executes (library x).exec h x.id s out ↔
      Objects.RegExpContext.Executed (native x) x.pattern.rule h x.id s out := by
  have brand : slots x x.id = some x.pattern.rule := by rw [slots,ite_eq_left rfl]
  exact Objects.RegExpContext.Entry.executes (ops := native x) (fn := builtinExec) lookup brand

def dispatch (x : Context) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,r] => if fn = .object StringFlags.replace then
      RegExpSubstitution.applyCall (library x) h receiver subject r
    else none
  | _ => none

def protocol (x : Context) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x}

def request (x : Context) (s r : Text) : Input :=
  ⟨.replace,text s,.object x.id,text r⟩

def invoke (x : Context) (s r : Text) (h : World) : Option (Text × World) := do
  let u ← StringTrim.locate (site false) h (text s)
  if (RegExpBirth.lookup x.name x.id).check u then
    let (.normal (some (.primitive (.text v))),t) ←
      Strings.Protocol.run .es2025 (protocol x) (request x s r) u | none
    return (v,t)
  else none

structure Called (x : Context) (s r : Text) (h : World) (answer : Text) (t : World) : Prop where
  string : ∃ u, StringMethodLoan.Resolved (site false) h (text s) u ∧
    (RegExpBirth.lookup x.name x.id).Read u ∧
    Strings.Protocol.Executed .es2025 (protocol x) (request x s r) u
      (.normal (some (text answer)),t)
  regexp : ∃ before v, getV (protocol x) before (request x s r) =
      some (.normal (.object StringFlags.replace),v) ∧
    RegExpSubstitution.Applied (library x) v (.object x.id)
      (text s) (text r) (.normal (text answer),t)

theorem called {x : Context} (ok : invoke x s r h = some (answer,t)) :
    Called x s r h answer t := by
  unfold invoke at ok
  obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next name =>
    obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next =>
      cases last
      have ran := Strings.Protocol.run_iff.mp sent
      obtain ⟨before,fn,v,get,_,_,hit⟩ := ran.returned
      refine ⟨⟨u,StringTrim.located found,Lookup.read name,ran⟩,before,v,?_⟩
      change dispatch x v fn (.object x.id) [text s,text r] = _ at hit
      rw [dispatch] at hit
      split at hit
      next same => subst fn; exact ⟨get,RegExpSubstitution.applied_iff.mp hit⟩
      next => cases hit
    next => cases last
  next => cases rest

def probe (x : Context) (n : String) (s : Text) (h : World) : Option World := do
  if (RegExpCursor.Method.test.lookup x.id).check h && (result n (text s)).check h then
    let (.normal _,t) ← RegExpUnit.test (library x).exec h (.object x.id) (text s) | none
    return t
  else none

def Probed (x : Context) (n : String) (s : Text) (h t : World) : Prop :=
  (RegExpCursor.Method.test.lookup x.id).Read h ∧ (result n (text s)).Read h ∧
  ∃ b, Outcome.Follows (Strings.Coerced (library x).exec.strings h (text s) .string
    (library x).exec.strings.codec.asText)
      (fun v u => Outcome.Follows (RegExpExec.Executes (library x).exec u x.id v)
        (fun a z w => (Completion.normal a.isSome,z) = w)) (.normal b,t)

theorem probed (ok : probe x n s h = some t) : Probed x n s h t := by
  unfold probe at ok
  split at ok
  next yes =>
    obtain ⟨look,arg⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨⟨c,u⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError | throwValue => cases tail
    | normal b =>
      cases tail
      exact ⟨Lookup.read look,Lookup.read arg,b,RegExpUnit.test_iff.mp hit⟩
  next => cases ok

end JsProof.Test262.RegExpStickyChain

import Test262RegExpReplaceCounterTrace

/-! The callback function is allocated while evaluating the second
argument, after lookup of String.prototype.replace. Dispatch uses the
inherited @@replace method and the installed function identity. -/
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
open RegExpSubstitution (Applied applyCall applied_iff)
open Strings.Protocol (Input getV Executed)
open RegExpTemplate (site)

def request (x : Frame) (s : Text) (fn : ObjectId) : Input :=
  ⟨.replace,text s,.object x.id,.object fn⟩

def dispatch (x : Frame) (c : Closure) (fn : ObjectId) (h : World) (f r : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject,replacement] => if f = .object StringFlags.replace then
      applyCall (installed x c fn) h r subject replacement else none
  | _ => none

def protocol (x : Frame) (c : Closure) (fn : ObjectId) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x c fn}

def fnObj := StringScripts.proto RegExpIterator.functionPrototype

def invoke (x : Frame) (s : Text) (c : Closure) (h : World) : Option (Text × World) := do
  let u ← StringTrim.locate (site false) (declareCounter c h) (text s)
  let (fn,w) := u.allocate fnObj
  let (.normal (some (.primitive (.text result))),t) ←
    Strings.Protocol.run .es2025 (protocol x c fn) (request x s fn) w | none
  return (result,t)

def Called (x : Frame) (s : Text) (c : Closure) (h : World) (result : Text) (t : World) :=
  ∃ u fn w before v, localVar (declareCounter c h) c.name = some (num c.initial) ∧
    StringMethodLoan.Resolved (site false) (declareCounter c h) (text s) u ∧
    u.allocate fnObj = (fn,w) ∧ u.node fn = none ∧
    Executed .es2025 (protocol x c fn) (request x s fn) w (.normal (some (text result)),t) ∧
    getV (protocol x c fn) before (request x s fn) = some (.normal (.object StringFlags.replace),v) ∧
    Applied (installed x c fn) v (.object x.id) (text s) (.object fn) (.normal (text result),t) ∧
    Ordered x c fn (text s) v t

theorem called (ok : invoke x s c h = some (result,t)) : Called x s c h result t := by
  obtain ⟨u,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,sent,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next =>
    cases last
    have ran := Strings.Protocol.run_iff.mp sent
    obtain ⟨b,f,v,read,_,_,hit⟩ := ran.returned
    let fn := (u.allocate fnObj).1
    refine ⟨u,fn,_,b,v,initialized _ _,StringTrim.located found,rfl,u.allocate_fresh fnObj,ran,?_⟩
    change dispatch x c fn v f (.object x.id) [text s,.object fn] = _ at hit
    rw [dispatch] at hit
    split at hit
    next same =>
      subst f
      have done := applied_iff.mp hit
      exact ⟨read,done,ordered done⟩
    next => cases hit
  next => cases last

end JsProof.Test262.RegExpReplaceCounter

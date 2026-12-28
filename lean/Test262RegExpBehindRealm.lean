import Test262RegExpNameMatches
import Test262RegExpBehindPattern

/-! The inherited symbol method is resolved before the actual match.
Dispatch runs the parsed backward matcher on its allocated object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBehind
open Objects
open Values (Text)
open RegExpTemplate (Frame text native)
open StringScripts (State World proto)
open StringMatchIterator (builtinExec)
open Strings.Protocol (Input getV)

def slots (x : Frame) (p : Objects.RegExpBehind.Rule) : RegExpDynamic.Slots Objects.RegExpBehind.Rule :=
  fun i => if i = x.id then some p else none

theorem branded (x : Frame) (p : Objects.RegExpBehind.Rule) :
    slots x p x.id = some p ∧ StringFlags.original x.scope x.id = some x.flags :=
  ⟨ite_eq_left rfl,(RegExpTemplate.original x).2⟩

def library (x : Frame) (p : Objects.RegExpBehind.Rule) : Objects.RegExpMatches.Ops State :=
  {RegExpTemplate.library x with
    exec := RegExpDynamic.dispatch Objects.RegExpBehind.run (native x) (slots x p) builtinExec}

theorem intrinsic {x : Frame} {p : Objects.RegExpBehind.Rule}
    (found : RegExpExec.Read (library x p).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x p).exec h x.id s = some out ↔
      Objects.RegExpBehind.Executed (native x) p t x.id s out := by
  dsimp only [library]
  rw [RegExpDynamic.dynamic Objects.RegExpBehind.run (ops := native x) (fn := builtinExec)
    found (branded x p).1]
  exact Objects.RegExpBehind.run_iff

def dispatch (x : Frame) (p : Objects.RegExpBehind.Rule) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject] => if fn = .object StringFlags.matcher then
      Objects.RegExpMatches.run (library x p) h receiver subject
    else none
  | _ => none

def protocol (x : Frame) (p : Objects.RegExpBehind.Rule) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x p}

def request (x : Frame) (s : Text) : Input := ⟨.matching,text s,.object x.id,.undef⟩

def invoke (x : Frame) (p : Objects.RegExpBehind.Rule) (s : Text) :=
  Strings.Protocol.run .es2025 (protocol x p) (request x s)

structure Invoked (x : Frame) (p : Objects.RegExpBehind.Rule) (s : Text) (h : World) (result : Objects.Value) (t : World) : Prop where
  string : Strings.Protocol.Executed .es2025 (protocol x p) (request x s) h
    (.normal (some result),t)
  regexp : ∃ before v, getV (protocol x p) before (request x s) =
      some (.normal (.object StringFlags.matcher),v) ∧
    Objects.RegExpMatches.Executed (library x p) v (.object x.id) (text s) (.normal result,t)

theorem invoked (ok : invoke x p s h = some (.normal (some result),t)) :
    Invoked x p s h result t := by
  have ran := Strings.Protocol.run_iff.mp ok
  obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
  refine ⟨ran,before,v,?_⟩
  change dispatch x p v fn (.object x.id) [text s] = _ at hit
  rw [dispatch] at hit
  split at hit
  next same => subst fn;exact ⟨read,Objects.RegExpMatches.run_iff.mp hit⟩
  next => cases hit

end JsProof.Test262.RegExpBehind

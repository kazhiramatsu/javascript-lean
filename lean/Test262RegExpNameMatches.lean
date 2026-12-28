import Test262RegExpNameCompile
import ObjectStringDispatchReturn

/-! Install String.prototype.match in the closed named-capture realm.
Ordinary GetMethod on the literal invokes the inherited symbol method.
Its RegExpExec dispatch runs the parsed term, not the layout record. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
open Objects
open Values (Text)
open RegExpTemplate (Frame text native)
open StringScripts (State World proto)
open StringMatchIterator (builtinExec)
open Strings.Protocol (Input getV)

def stringId := RegExpTemplate.initial.nodes.length
def site : StringMethodLoan.Site := ⟨PrimitiveHome.key "match",stringId⟩

def initial : World :=
  let h := RegExpTemplate.initial
  let o := ((h.node 13).getD {}).put site.key (BoxedBrand.link stringId)
  let t := h.setNode 13 o
  let fn := proto RegExpIterator.functionPrototype
  ((t.setNode StringFlags.matcher fn).allocate fn).2

def slots (x : Frame) (p : RegExpNamedContext.Program) : RegExpDynamic.Slots RegExpNamedContext.Program :=
  fun i => if i = x.id then some p else none

theorem branded (x : Frame) (p : RegExpNamedContext.Program) :
    slots x p x.id = some p ∧ StringFlags.original x.scope x.id = some x.flags :=
  ⟨ite_eq_left rfl,(RegExpTemplate.original x).2⟩

def library (x : Frame) (p : RegExpNamedContext.Program) : Objects.RegExpMatches.Ops State :=
  {RegExpTemplate.library x with
    exec := RegExpDynamic.dispatch RegExpNamedContext.run (native x) (slots x p) builtinExec}

theorem intrinsic {x : Frame} {p : RegExpNamedContext.Program}
    (found : RegExpExec.Read (library x p).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x p).exec h x.id s = some out ↔
      RegExpNamedContext.Executed (native x) p t x.id s out := by
  dsimp only [library]
  rw [RegExpDynamic.dynamic RegExpNamedContext.run (ops := native x) (fn := builtinExec)
    found (branded x p).1]
  exact RegExpNamedContext.run_iff

def dispatch (x : Frame) (p : RegExpNamedContext.Program) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject] => if fn = .object StringFlags.matcher then
      Objects.RegExpMatches.run (library x p) h receiver subject
    else none
  | _ => none

def protocol (x : Frame) (p : RegExpNamedContext.Program) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x p}

def request (x : Frame) (s : Text) : Input := ⟨.matching,text s,.object x.id,.undef⟩

def invoke (x : Frame) (p : RegExpNamedContext.Program) (s : Text) :=
  Strings.Protocol.run .es2025 (protocol x p) (request x s)

structure Invoked (x : Frame) (p : RegExpNamedContext.Program) (s : Text) (h : World) (i : ObjectId) (t : World) : Prop where
  string : Strings.Protocol.Executed .es2025 (protocol x p) (request x s) h
    (.normal (some (.object i)),t)
  regexp : ∃ before v, getV (protocol x p) before (request x s) =
      some (.normal (.object StringFlags.matcher),v) ∧
    Objects.RegExpMatches.Executed (library x p) v (.object x.id) (text s) (.normal (.object i),t)

theorem invoked (ok : invoke x p s h = some (.normal (some (.object i)),t)) :
    Invoked x p s h i t := by
  have ran := Strings.Protocol.run_iff.mp ok
  obtain ⟨before,fn,v,read,_,_,hit⟩ := ran.returned
  refine ⟨ran,before,v,?_⟩
  change dispatch x p v fn (.object x.id) [text s] = _ at hit
  rw [dispatch] at hit
  split at hit
  next same => subst fn;exact ⟨read,Objects.RegExpMatches.run_iff.mp hit⟩
  next => cases hit

end JsProof.Test262.RegExpNameMatch

import Test262RegExpDirectionalPattern
import Test262StringPatternRealm
import Test262RegExpTemplateRealm
import ObjectRegExpNamedDispatch
import ObjectRegExpMatches

/-! The allocated identity supplies both the internal flags read
by the standard accessors and the matcher selected by dynamic exec.
The input string is a primitive. No user-defined methods are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace JsProof.Test262.RegExpDirectional
open Objects
open Objects.RegExpDirections (Term Rule Dir)
open Values (Text Datum)

open StringScripts (State World)
open StringMatchIterator (builtinExec)
open Strings.Protocol (Input getV)
open RegExpTemplate (text)

structure Frame where
  id : ObjectId
  flags : Text

def Frame.scope (x : Frame) : StringFlags.Scope := {slots := [(x.id,x.flags)]}

def native (x : Frame) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with getter := StringFlags.getter x.scope}

def allocate (p : Literal) (h : World) : Frame × World :=
  let (i,r) := StringFlags.create ⟨h,{}⟩ p.flags
  (⟨i,p.flags⟩,r.heap)

def Allocated (p : Literal) (h : World) (x : Frame) (t : World) :=
  allocate p h = (x,t) ∧ h.node x.id = none ∧ t.node x.id = some StringFlags.literal ∧
    StringFlags.original x.scope x.id = some p.flags

theorem allocated (p : Literal) (h : World) :
    Allocated p h (allocate p h).1 (allocate p h).2 :=
  ⟨rfl,(StringFlags.fresh ⟨h,{}⟩ p.flags).1,(StringFlags.fresh ⟨h,{}⟩ p.flags).2.1,
    (StringFlags.fresh ⟨h,{}⟩ p.flags).2.2.1⟩

def slots (x : Frame) (p : Rule) : RegExpDynamic.Slots Rule :=
  fun i => if i = x.id then some p else none

theorem branded (x : Frame) (p : Rule) :
    slots x p x.id = some p ∧ StringFlags.original x.scope x.id = some x.flags :=
  by
  refine ⟨ite_eq_left rfl,?_⟩
  rw [StringFlags.original,Frame.scope,List.find?_cons]
  dsimp only
  rw [show (x.id == x.id) = true from Nat.beq_refl _]
  rfl

def library (x : Frame) (p : Rule) : Objects.RegExpMatches.Ops State :=
  {flagsGetter := StringFlags.accessor, arrayPrototype := 1, budget := fun s => s.length + 2,
    exec := RegExpDynamic.dispatch RegExpDirections.run (native x) (slots x p) builtinExec}

theorem intrinsic {x : Frame} {p : Rule}
    (found : RegExpExec.Read (library x p).exec h x.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.run (library x p).exec h x.id s = some out ↔
      RegExpDirections.Executed (native x) p t x.id s out := by
  dsimp only [library]
  rw [RegExpDynamic.dynamic RegExpDirections.run (ops := native x) (fn := builtinExec)
    found (branded x p).1]
  exact RegExpDirections.run_iff

def dispatch (x : Frame) (p : Rule) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [subject] => if fn = .object StringFlags.matcher then
      Objects.RegExpMatches.run (library x p) h receiver subject
    else none
  | _ => none

def protocol (x : Frame) (p : Rule) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x p}

def request (x : Frame) (s : Text) : Input := ⟨.matching,text s,.object x.id,.undef⟩

def invoke (x : Frame) (p : Rule) (s : Text) :=
  Strings.Protocol.run .es2025 (protocol x p) (request x s)

structure Invoked (x : Frame) (p : Rule) (s : Text) (h : World) (result : Objects.Value) (t : World) : Prop where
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

end JsProof.Test262.RegExpDirectional

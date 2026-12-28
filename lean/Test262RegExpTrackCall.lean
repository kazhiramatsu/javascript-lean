import Test262RegExpTrackPattern
import Test262RegExpNameCreate

/-! Instantiate an ordinary RegExp literal in the fresh realm. Both
test and exec use the same object identity and internal matcher. The
lexical pattern and execution flags are checked before any assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTrack
open Objects
open Values (Text)
open RegExpNameCreate (create Created created Source)
open RegExpTracks (Term)
open RegExpCursor (Method)
open RegExpTemplate (Frame)
open RegExpSteps (ops)
open StringScripts (World State)
open StringMatchIterator (builtinExec)
open Strings.Composition (text)
open RegExpCore (AnswerId)

def literal (s f : Text) : Source := ⟨true,⟨s,some f⟩⟩

structure Instance where
  receiver : ObjectId
  body : Term

def prepare (d : Bool) (s f : Text) (h : World) : Option (Instance × World) := do
  let p ← pattern d s f
  let (x,u) ← create (header d) (literal s f) h
  return (⟨x.id,p⟩,u)

structure Installed (d : Bool) (s f : Text) (h : World) (x : Instance) (u : World) : Prop where
  parsed : Parsed d s f x.body
  created : ∃ y, Created (header d) (literal s f) h y u ∧
    y.id = x.receiver ∧ y.pattern = x.body.layout

theorem installed (ok : prepare d s f h = some (x,u)) : Installed d s f h x u := by
  unfold prepare at ok
  obtain ⟨body,code,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨frame,_⟩,built,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have facts := created built
  exact ⟨parsed code,frame,facts,rfl,Option.some.inj (facts.code.symm.trans (parsed code).layout)⟩

def Instance.slots (x : Instance) : RegExpDynamic.Slots Term := fun i =>
  if i = x.receiver then some x.body else none

theorem Instance.branded (x : Instance) : x.slots x.receiver = some x.body := by
  rw [Instance.slots,ite_eq_left rfl]

variable (extra : RegExpTracks.Extend State) {x : Instance} {s : Text} {h t : World}

def invoke (x : Instance) (h : World) (s : Text) : Option (AnswerId × World) := do
  if Strings.allowed s && (Method.exec.lookup x.receiver).check h then
    let (.normal answer,t) ← RegExpTracks.run extra ops x.body h x.receiver s | none
    return (answer,t)
  none

structure Invoked (x : Instance) (h : World) (s : Text) (answer : AnswerId) (t : World) : Prop where
  valid : s.Representable
  method : (Method.exec.lookup x.receiver).Read h
  intrinsic : RegExpDynamic.exec (RegExpTracks.run extra) ops x.slots h
    (.object x.receiver) (text s) = some (.normal answer,t)
  executed : RegExpTracks.Executed extra ops x.body h x.receiver s (.normal answer,t)

theorem invoked (ok : invoke extra x h s = some (a,t)) : Invoked extra x h s a t := by
  unfold invoke at ok
  split at ok
  next good =>
    obtain ⟨allowed,method⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨⟨result,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError | throwValue => cases rest
    | normal ans =>
      cases rest
      have valid := Strings.allowed_iff.mp allowed
      refine ⟨valid,RegExpMatch.Lookup.read method,?_,(RegExpTracks.run_iff extra).mp ran⟩
      rw [RegExpDynamic.intrinsic _ x.branded,Strings.Composition.as_text valid]
      exact ran
  next => cases ok

def methods (x : Instance) := RegExpDynamic.dispatch (RegExpTracks.run extra) ops x.slots builtinExec

theorem Invoked.test (ok : Invoked extra x h s a t) :
    RegExpUnit.test (methods extra x) h (.object x.receiver) (text s) =
      some (.normal a.isSome,t) := by
  have agree := RegExpDynamic.test_agrees (RegExpTracks.run extra) (ops := ops)
    (fn := builtinExec) ok.valid x.branded ok.method
  rw [ok.intrinsic] at agree
  exact agree

end JsProof.Test262.RegExpTrack

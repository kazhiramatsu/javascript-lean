import ObjectRegExpPunctuation
import Test262RegExpSweep

/-! Constructor calls take the actual primitive sum of the
backslash and the indexed character. The flags argument is a string.
The accepted source is linked to the single-unit execution rule. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text)
open Objects.RegExpPunctuation (punctuation singleton decode)
open RegExpConstructor (raw ready Initialized)
open StringFlags (Realm create)
open StringScripts (State World getter)
open RegExpSweep (Live text Input)
open RegExpGlyph (Frame)
open RegExpModifier (initial)

def pat (u : Nat) : Text := [92,u]
def flags : Text := [103]

def operations (scope : StringFlags.Scope) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps scope 0 none with accepts := fun p f => (decode p f).isSome}

theorem range (ok : punctuation u = true) : 32 ≤ u ∧ u < 127 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem permitted (ok : punctuation u = true) : Strings.allowed (pat u) = true := by
  have lt : u < 65536 := Nat.lt_trans (range ok).2 (by decide)
  change (true && (decide (u < 65536) && true)) && true = true
  rw [decide_eq_true lt];rfl

theorem recognized (ok : punctuation u = true) : decode (pat u) flags = some (singleton u) := by
  unfold pat flags
  rw [decode,ite_eq_left ok]

structure Constructed (r : Realm) (u : Nat) (i : ObjectId) (t : Realm) : Prop where
  path : RegExpModifier.ctorName.Read r.heap
  added : Input.Evaluated r.heap (.add [92] [u]) (pat u)
  brand : StringFlags.isRegExp r.scope r.heap (text (pat u)) = some (.normal false,r.heap)
  prototype : RegExpModifier.proto.Read r.heap
  fresh : r.heap.node i = none
  code : decode (pat u) flags = some (singleton u)
  initialized : ∃ h, r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    h.node i = some (raw StringFlags.prototype) ∧
    Initialized (operations r.scope) h i (text (pat u)) flags
      (.normal (ready i (pat u) flags),t.heap)
  registered : StringFlags.original t.scope i = some flags
  after : Live t.heap i 0

theorem construct {r : Realm} (frame : Frame r.heap) (ok : punctuation u = true) :
    Constructed r u (create r flags).1 (create r flags).2 := by
  have valid := permitted ok
  have compiled := recognized ok
  have created := StringFlags.fresh r flags
  let temp := (r.heap.allocate (raw StringFlags.prototype)).2
  refine ⟨RegExpGlyph.name frame,Input.evaluated (t := .add [92] [u]) valid _,rfl,
    RegExpGlyph.prototype frame,created.1,compiled,⟨temp,rfl,r.heap.node_allocate _,?_⟩,
    created.2.2.1,frame.grow StringFlags.literal,?_,created.2.1⟩
  · refine .normal (RegExpConstructor.convert_iff.mp
      (Strings.MatchCreation.primitive valid _ temp)) (.normal (Strings.coerce_iff.mp
      (Strings.MatchCreation.primitive (s := flags) rfl _ temp)) ⟨?_,?_⟩)
    · change (decode (pat u) flags).isSome = true
      rw [compiled];rfl
    · exact .normal (RegExpConstructor.set_zero r.heap _ getter 2) rfl
  · cases previous : initial.heap.node r.heap.nodes.length with
    | none => exact previous
    | some a =>
      have found := frame _ _ previous
      have vacant : r.heap.node r.heap.nodes.length = none := created.1
      rw [vacant] at found
      cases found

end JsProof.Test262.RegExpPunctuation

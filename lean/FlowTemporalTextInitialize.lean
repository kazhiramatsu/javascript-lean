import Test262TemporalText
import FlowTemporalInvalidArray

/-!
Retain both addresses across the two source orders of the outer array
and the optional constructor. A row's indexed reads are independent
of the expected result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (setup setup_iff setup_preserves array array_iff array_preserves
  unpack unpack_iff)
open TemporalWorld (load load_iff loaded)


def prepare (r : TemporalInvalid.Realm) (p : TemporalText.Program) :
    Code S (ObjectId × ObjectId) :=
  if p.early then
    (setup r p.binding).bind fun i => (array r (p.examples.map Example.row)).bind fun a => .done (i,a)
  else
    (array r (p.examples.map Example.row)).bind fun a => (setup r p.binding).bind fun i => .done (i,a)

theorem prepare_iff : Runs sys (prepare r p) w (i,a) t ↔ Initialize r w p i a t := by
  constructor
  · intro ran
    rw [prepare] at ran
    cases early : p.early with
    | true =>
      rw [early,ite_eq_left rfl,Runs.bind_iff] at ran
      obtain ⟨_,_,one,tail⟩ := ran
      obtain ⟨_,_,two,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .early early (setup_iff.mp one) (array_iff.mp two)
    | false =>
      rw [early,ite_eq_right Bool.false_ne_true,Runs.bind_iff] at ran
      obtain ⟨_,_,one,tail⟩ := ran
      obtain ⟨_,_,two,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .late early (array_iff.mp one) (setup_iff.mp two)
  · intro ok
    cases ok with
    | early h one two =>
      rw [prepare,h,ite_eq_left rfl]
      exact Runs.bind (setup_iff.mpr one) (Runs.bind (array_iff.mpr two) .done)
    | late h one two =>
      rw [prepare,h,ite_eq_right Bool.false_ne_true]
      exact Runs.bind (array_iff.mpr one) (Runs.bind (setup_iff.mpr two) .done)

theorem prepare_preserves (ok : Initialize r w p i a t) : w.extendsHeap t := by
  cases ok with
  | early _ one two => exact World.append (setup_preserves one) (array_preserves two)
  | late _ one two => exact World.append (array_preserves one) (setup_preserves two)


variable {n : Nat}

def readRow (a : ObjectId) (n : Nat) (e : TemporalText.Example) : Code S Unit :=
  (load a (Assign.indexKey n)).bind fun cell => unpack e.row cell

theorem read_iff : Runs sys (readRow a n e) w () t ↔
    ∃ cell, Reads w.heap a (Assign.indexKey n) cell ∧ TemporalInvalid.Unpack w e.row cell ∧ w = t := by
  rw [readRow,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,second⟩
    obtain ⟨read,rfl⟩ := load_iff.mp first
    exact ⟨_,read,unpack_iff.mp second⟩
  · rintro ⟨_,read,unpack⟩
    exact ⟨_,_,loaded read,unpack_iff.mpr unpack⟩

end JsProof.Test262.TemporalTextComposition

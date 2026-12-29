import Test262AtomicFifoAdmission
import ObjectArrayJoinTrace

/-!
The host Test262 report queue converts agent numbers to strings. Each admitted agent is a single decimal digit. With these elements join and an empty separator retain the exact order and hence admit an inverse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

open Objects.ArrayJoin (render)

def digit (i : Nat) : Text := [48+i]

theorem digit_input (member : i ∈ agents) :
    NumberText.render (.ofNat i) = some (digit i) := by
  have three : i = 0 ∨ i = 1 ∨ i = 2 := by
    simpa only [agents,List.mem_cons,List.not_mem_nil,or_false] using member
  rcases three with rfl|rfl|rfl <;> exact AtomicBatch.decimal_ok rfl

def join (ids : List Nat) := render [] 0 [] (ids.map digit)

theorem dense {ids : List Nat} (len : ids.length ≤ 4) (obj : Nat) :
    AtomicBatch.Pushed obj 0 (ids.map digit) (AtomicBatch.writes obj 0 (ids.map digit)) := by
  apply AtomicBatch.pushes
  rw [Nat.zero_add,List.length_map]
  exact len

theorem render_digits (ids : List Nat) (k : Nat) (acc : Text) :
    render [] k acc (ids.map digit) = acc ++ ids.map (48+·) := by
  induction ids generalizing k acc with
  | nil => exact (List.append_nil _).symm
  | cons i ids ih =>
    rw [List.map_cons,render,List.append_nil,ite_self,ih,List.append_assoc]
    rfl

theorem chars (ids : List Nat) : join ids = ids.map (48+·) := render_digits ids 0 []

theorem digit_inj : digit x = digit y ↔ x = y := by
  constructor
  · exact fun e => Nat.add_left_cancel (List.cons.inj e).1
  · exact fun e => congrArg _ e

theorem join_inj {xs ys : List Nat} : join xs = join ys ↔ xs = ys := by
  constructor
  · rw [chars,chars]
    induction xs generalizing ys with
    | nil => cases ys <;> intro eq <;> cases eq <;> rfl
    | cons x xs ih =>
      cases ys with
      | nil => intro bad; cases bad
      | cons y ys =>
        intro same
        obtain ⟨eq,rest⟩ := List.cons.inj same
        have found : x = y := Nat.add_left_cancel eq
        rw [found,ih rest]
  · exact fun e => congrArg _ e

end JsProof.Test262.AtomicFifo

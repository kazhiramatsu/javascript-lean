import Test262IteratorQuota
import Test262IteratorCrossBrand
import ObjectIteratorAppend
import ObjectPrototype

/-! A live array iterator uses the indexed machine on every request.
The two mathematical natural numbers in the private sequence register
encode nextIndex and the object identity. Neither is a JS BigInt
conversion. Once source is cleared the machine never consults length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open Objects Values
open Iteration.Indexed (World Cursor plain next Step)
open IteratorPass (layout)
open IteratorTrace (Memory Cell Response data sequence)

def slot : Option ObjectId → Datum
  | none => .undef
  | some i => .big (.ofNat i)

def store (j : ObjectId) (w : World Cell) :=
  sequence w.heap j [.big (.ofNat w.cursor.index),slot w.cursor.source]

def load (j : ObjectId) (h : Memory) : Option Cursor := do
  let [.big (.ofNat k),v] ← (data h).sequences.lookup j | none
  match v with
  | .undef => return ⟨none,.value,k⟩
  | .big (.ofNat i) => return ⟨some i,.value,k⟩
  | _ => none

theorem restored (j : ObjectId) (w : World Cell) :
    load j (store j w) = some ⟨w.cursor.source,.value,w.cursor.index⟩ := by
  obtain ⟨h,⟨a,kind,n⟩⟩ := w
  unfold load
  have stored : (data (store j ⟨h,⟨a,kind,n⟩⟩)).sequences.lookup j =
      some [.big (.ofNat n),slot a] := by
    change ((j,[.big (.ofNat n),slot a])::(data h).sequences).lookup j = _
    rw [List.lookup_cons,show (j == j) = true from Nat.beq_refl _]
  rw [stored]
  cases a <;> rfl

def advance (j : ObjectId) (h : Memory) : Option Response := do
  let c ← load j h
  let (i,w) ← next (plain layout) ⟨h,c⟩
  return (.normal (.object i),store j w)

theorem advanced {j h out} (ok : advance j h = some out) :
    ∃ c i w, load j h = some c ∧ Step (plain layout) ⟨h,c⟩ (i,w) ∧
      out = (.normal (.object i),store j w) ∧
      load j out.2 = some ⟨w.cursor.source,.value,w.cursor.index⟩ := by
  obtain ⟨c,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨c,i,w,got,Iteration.Indexed.step_iff.mp ran,rfl,restored _ _⟩

theorem after_done {j h k} (finished : load j h = some ⟨none,.value,k⟩) :
    let (i,w) := Iteration.Indexed.finish layout ⟨h,⟨none,.value,k⟩⟩
    advance j h = some (.normal (.object i),store j w) ∧
      load j (store j w) = some ⟨none,.value,k⟩ := by
  dsimp only
  constructor
  · rw [advance,finished]; rfl
  · rw [restored]; rfl

end JsProof.Test262.IteratorMapped

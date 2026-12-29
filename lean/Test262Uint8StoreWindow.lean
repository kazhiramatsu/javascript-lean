import Test262Uint8StoreMemory

/-!
A fixed subarray of a fresh unshared buffer has the same backing memory as its parent. Successful and abrupt commits use the same byte prefix. Only the successful case creates the report object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Store
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open JsProof.Objects.Uint8Text

structure Target where
  before : List Nat
  view : List Nat
  after : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.full (data : List Nat) : Target := ⟨[],data,[]⟩

def Target.bytes (b : Target) := b.before ++ (b.view ++ b.after)

def Target.put (b : Target) (data : List Nat) :=
  { b with view := data ++ b.view.drop data.length }

def Target.window (b : Target) (id : Nat) : TypedArrays.View :=
  ⟨.uint8,id,b.before.length,some b.view.length⟩

def Target.record (b : Target) (id : Nat) : TypedArrays.Witness :=
  ⟨id+1,b.window id,.live b.bytes.length⟩

def Ready (b : Target) := b.bytes.length < 2^53 ∧ Octets b.bytes

def ready (b : Target) :=
  decide (b.bytes.length < 2^53) && b.bytes.all (fun x => decide (x < 256))

theorem ready_iff : ready b = true ↔ Ready b := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq,octets_iff]; exact Iff.rfl

theorem Target.fits (b : Target) (id : Nat) :
    (b.window id).Fits b.bytes.length := by
  apply (TypedArrays.fixed_iff (count := b.view.length) rfl).mpr
  change b.before.length + b.view.length*1 ≤ (b.before ++ (b.view ++ b.after)).length
  rw [Nat.mul_one,List.length_append,List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem Target.live (b : Target) (id : Nat) :
    (b.record id).outOfBounds = false ∧ (b.record id).length = some b.view.length :=
  ⟨TypedArrays.live_iff.mpr (b.fits id),TypedArrays.live_length (b.fits id)⟩

theorem Ready.allocated (ok : Ready b) :
    Slots.create false b.bytes.length none = some (.array b.bytes.length none) := by
  rw [Slots.create,Option.getD_none,ite_eq_left ⟨Nat.le_refl _,ok.1⟩]
  rfl

theorem Target.kept (b : Target) (fit : xs.length ≤ b.view.length) :
    (b.put xs).view.length = b.view.length ∧ (b.put xs).bytes.length = b.bytes.length := by
  have equal : (b.put xs).view.length = b.view.length := by
    rw [put]; dsimp only
    rw [List.length_append,List.length_drop,Nat.add_sub_of_le fit]
  exact ⟨equal,by simp only [bytes,List.length_append,equal]; rfl⟩

def readKey := Key.string [114,101,97,100]
def writtenKey := Key.string [119,114,105,116,116,101,110]

def reportObject (proto : ObjectId) (r : Report) : Object := {
  prototype := some proto
  properties := [(readKey,.fresh (sizeValue r.read)),(writtenKey,.fresh (sizeValue r.written))]
}

theorem reported (proto : ObjectId) (r : Report) :
    (reportObject proto r).prototype = some proto ∧
    (reportObject proto r).creationOrder = [readKey,writtenKey] ∧
    (reportObject proto r).own readKey = some (.fresh (sizeValue r.read)) ∧
    (reportObject proto r).own writtenKey = some (.fresh (sizeValue r.written)) :=
  ⟨rfl,rfl,rfl,rfl⟩

structure Copied (b : Target) (r : Decoded) (id : Nat) (h t : Bytes) : Prop where
  initial : paint id 0 b.bytes zeros = some h
  store : paint id b.before.length r.bytes h = some t
  previous : ∀ le, Points id le h 0 b.bytes
  final : ∀ le, Points id le t 0 (b.put r.bytes).bytes
  frame : ∀ k j, k ≠ id ∨ j < b.before.length ∨ b.before.length+r.written ≤ j →
    t k j = h k j

theorem copy (ok : Ready b) (decoded : Bounded n b.view.length r) (id : Nat) :
    ∃ h t, Copied b r id h t := by
  obtain ⟨h,beginning⟩ := paint_total id 0 zeros ok.2
  obtain ⟨t,commit⟩ := paint_total id b.before.length h decoded.octets
  have pre := fun le => painted (paint_sound beginning le) ok.2
  refine ⟨h,t,beginning,commit,pre,?_,fun _ _ outside =>
    not_touched (paint_sound commit true) outside⟩
  intro le
  have endPoint := paint_sound commit le
  rw [← Nat.zero_add b.before.length] at endPoint
  exact Points.writeWindow (view := b.view) (before := b.before) (post := b.after)
    (pre le) endPoint decoded.octets decoded.writes

theorem no_writes {id : Nat} (ok : Copied b r id h t) (zero : r.written = 0) : h = t := by
  have unchanged := ok.store
  rw [List.eq_nil_of_length_eq_zero zero,paint] at unchanged
  exact Option.some.inj unchanged

end JsProof.Test262.Uint8Store

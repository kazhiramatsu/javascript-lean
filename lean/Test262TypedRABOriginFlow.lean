import Test262TypedRABOriginBirth
import Test262TypedRABOriginEdit
import Test262TypedRABFillEffect

/-!
Each constructor call uses the source state at that program point.
An assertion expecting an exception must prove the invalid-input
route. A valid empty view creates a fresh zero-length output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (Packet pack)
open ForOf.Resize (load observed number_of_scalar)

open IteratorRegrow (Views)
open IteratorResize (extent owner)
open IteratorStable (Setup)
open IteratorResizeEdit (unpackCells)
open TypedRABBatch (perform Update Updated)

open TypedArrays.Copy (plan)
open TypedArrays.Construction (Initialized)

def inspect (r : Region) (s : Buffer) (want : Option Packet) : Bool :=
  match r.length s.size,want with
  | none,none => true
  | some n,some ys => below (column r s) n && decide (values (column r s) n = ys)
  | _,_ => false

inductive Observed (r : Region) (s : Buffer) (e d : Element) (le : Bool) (b : Block) :
    Option Packet → Prop where
  | invalid : plan (r.record e b) d = .invalid →
      (∀ id, TypedArrays.Copy.Route.reply d id (plan (r.record e b) d) = .typeError) →
      Observed r s e d le b none
  | created : (∀ id, owner < id → Returned (r.record e b) d n id le b.data (column r s) ys) →
      Observed r s e d le b (some ys)

def run (vs : Views) (s : Buffer) : Command → Option Buffer
  | .update a => edit s a
  | .construct x want => if inspect (vs.get x) s want then some s else none

def step (vs : Views) (packet : Packet) (a : Command) : Option Packet :=
  (run vs (unpackCells packet) a).map pack

def Action (vs : Views) (s : Buffer) (e d : Element) (le : Bool)
    (b : Block) (t : Buffer) (u : Block) : Command → Prop
  | .update a => Edited s e le b a t u
  | .construct x want => Observed (vs.get x) s e d le b want ∧ t = s ∧ u = b

structure Transition (vs : Views) (e d : Element) (le : Bool) (p : Packet) (b : Block)
    (a : Command) (q : Packet) (u : Block) : Prop where
  action : ∃ t, Action vs (unpackCells p) e d le b t u a ∧ q = pack t
  stored : Image e le (unpackCells q) u

variable {e d : Element} {s : Buffer} {b : Block} {r : Region} {le : Bool}
  {p q : Packet} {a : Command} {vs : Views}

theorem observed {want : Option Packet} (image : Image e le s b) (same : big e = big d)
    (ok : inspect r s want = true) :
    Observed r s e d le b want := by
  unfold inspect at ok
  cases live : r.length s.size with
  | none =>
    rw [live] at ok
    cases want with
    | some => cases ok
    | none =>
      have bad : plan (r.record e b) d = .invalid := by
        rw [plan,IteratorResize.measured image,live]
      exact .invalid bad (fun _ => by rw [bad];rfl)
  | some n =>
    rw [live] at ok
    cases want with
    | none => cases ok
    | some ys =>
      obtain ⟨small,equal⟩ := Bool.and_eq_true_iff.mp ok
      exact .created (returned image live same small (of_decide_eq_true equal))

theorem transition (image : Image e le (unpackCells p) b) (same : big e = big d)
    (ok : step vs p a = some q) : ∃ u, Transition vs e d le p b a q u := by
  obtain ⟨t,acted,eq⟩ := Assign.map_some ok
  cases a with
  | update m =>
    obtain ⟨u,made,stored⟩ := edited (a:=m) image acted
    cases eq
    exact ⟨u,⟨t,made,rfl⟩,IteratorResizeEdit.transfer stored⟩
  | construct x want =>
    rw [run] at acted
    split at acted
    · next checked =>
      cases acted
      cases eq
      exact ⟨b,⟨_,⟨observed image same checked,rfl,rfl⟩,rfl⟩,IteratorResizeEdit.transfer image⟩
    · cases acted
end JsProof.Test262.TypedRABOrigin

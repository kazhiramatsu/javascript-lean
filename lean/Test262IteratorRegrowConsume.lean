import Test262IteratorRegrowSyntax

/-!
One observation with no resize callback. A consumer reads exactly
the requested sequence and leaves the buffer untouched. Array.from
observations include the fresh array's own descriptors and length.
An expected TypeError must come directly from the first next call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Fill written extent Region Site Name Row Final
  Trace Plan HeapState layout owner method iterator heap)


def Program.plan (p : Program) (x : Name) : Plan := ⟨p.views.get x,p.kind,none⟩

def rows (kind : Kind) : Nat → List Nat → List Row
  | _,[] => []
  | i,x :: xs =>
    (match kind with | .entry => Row.pair i x | _ => .item x) :: rows kind (i+1) xs

def compare (p : Program) (s : Buffer) (x : Name) (xs : List Nat) : Bool :=
  decide (xs.length ≤ 8) && (IteratorResize.run (p.plan x) s).any (fun z =>
    decide (z.1 = .complete ∧ z.2.rev.reverse = rows p.kind 0 xs))

def failed (p : Program) (s : Buffer) (x : Name) : Bool :=
  match IteratorResize.pull s (p.views.get x) 0 p.kind with
  | .typeError => true
  | _ => false

def Started (k : Kind) : Prop :=
  IteratorIndexed.invoke heap true owner (method k) = some (iterator k) ∧
  IteratorIndexed.inherited (iterator k).active (iterator k).id = true

theorem started (k : Kind) : Started k :=
  ⟨(IteratorResize.borrowed k).1,(IteratorResize.borrowed k).2.1⟩

variable {p : Program} {e : Element} {le : Bool} {b c : Block} {s : Buffer} {x : Name}
  {xs : List Nat}

theorem unchanged {q : Plan} {t w z} (steps : Trace e le q t b w z c)
    (pureReads : q.change = none) : c = b := by
  induction steps with
  | failed | ended => rfl
  | next _ _ body _ ih =>
    cases body with
    | keep => exact ih
    | change due =>
      rw [IteratorResize.State.due,pureReads] at due
      cases due

structure Collected (p : Program) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (x : Name) (xs : List Nat) : Prop where
  call : Started p.kind
  read : ∃ z, Trace e le (p.plan x) {memory:=s} b (iterator p.kind).active z b ∧
    z.1 = .complete ∧ z.2.rev.reverse = rows p.kind 0 xs
  result : ∀ h : HeapState, ∃ u t,
    Dense.Result h (some layout.array) (xs.map Indexed.number) u t

theorem collected (image : Image e le s b) (ok : compare p s x xs = true) :
    Collected p e le s b x xs := by
  obtain ⟨bound,check⟩ := Bool.and_eq_true_iff.mp ok
  have small := of_decide_eq_true bound
  cases ran : IteratorResize.run (p.plan x) s with
  | none => rw [ran] at check; cases check
  | some z =>
    rw [ran] at check
    have target : z.1 = .complete ∧ z.2.rev.reverse = rows p.kind 0 xs :=
      of_decide_eq_true check
    obtain ⟨_,_,steps,_⟩ := IteratorResize.execution image ran
    rw [unchanged steps rfl] at steps
    refine ⟨started _,⟨_,steps,target⟩,fun h => Dense.materialize h _ ?_⟩
    rw [List.length_map]
    exact Nat.le_trans small (by decide)

structure Raised (p : Program) (e : Element) (le : Bool) (b : Block) (x : Name) : Prop where
  call : Started p.kind
  fresh : Arrays.construct (some layout.array) [] = some (Arrays.build (some layout.array) 0 [])
  first : ∀ h : HeapState, IteratorResize.request (p.views.get x) e le b
    (IteratorResize.here h p.kind 0) = some .typeError

theorem raised (image : Image e le s b) (bad : failed p s x = true) : Raised p e le b x := by
  cases seen : IteratorResize.pull s (p.views.get x) 0 p.kind <;>
    rw [failed,seen] at bad <;> try cases bad
  exact ⟨started _,Arrays.construct_empty _,IteratorResize.rejected image seen⟩
end JsProof.Test262.IteratorRegrow

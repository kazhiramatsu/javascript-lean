import Test262TypedRABOffsetResult

/-!
Compose the two calls on a single live, unshared resizable block.
The second shrink starts at the first call's returned state, with no
newly created buffer. Resizes assume host allocation success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Prepared Span)
open TypedArrays.Species (Arguments Produced)
open TypedSpecies (resultId)
open TypedRABCallback (source home selected choose)
open TypedArrayStates (bufferId targetId)
open TypedRABLength (Shape Created created)
open TypedArrayBrands (number)
open TypedGetter (Returned)
open TypedRABSpan (request ops Converted)
open IteratorSearch (Edit start update)
open Resizable (Block Resize resized)

def Program.initial (p : Program) : Block := ⟨p.capacity,p.capacity,DataViews.zeros⟩
def restore (p : Program) (b : Block) : Block :=
  resized bufferId (resized bufferId b 0) p.capacity

structure Cycle (p : Program) (b : Block) (count : Option Nat) (q : Want) : Prop where
  shrink : Resize bufferId b 0 true (true,resized bufferId b 0)
  index : DataViews.toIndex (.ofNat p.edit.size) = .ok p.capacity
  grow : Resize bufferId (resized bufferId b 0) p.edit.size true (true,restore p b)
  size : (restore p b).size = p.capacity
  restored : ResultView p count q

def verify (p : Program) : Bool :=
  decide (0 < p.offset ∧ p.capacity ≤ 4096) && p.check none p.tracked &&
    p.check (some p.count) p.fixed

structure Passed (p : Program) : Prop where
  tracked : Cycle p p.initial none p.tracked
  fixed : Cycle p (restore p p.initial) (some p.count) p.fixed
  lengths : p.tracked.length = p.capacity - p.offset ∧ p.fixed.length = 0

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨prev,fixed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,auto⟩ := Bool.and_eq_true_iff.mp prev
  obtain ⟨positive,small⟩ := of_decide_eq_true bounds
  have index : DataViews.toIndex (.ofNat p.edit.size) = .ok p.capacity :=
    DataViews.index_natural (Nat.le_trans small (by decide))
  have a := result positive auto
  have b := result positive fixed
  exact ⟨⟨.transferred (Nat.zero_le _),index,.transferred (Nat.le_refl _),rfl,a⟩,
    ⟨.transferred (Nat.zero_le _),index,.transferred (Nat.le_refl _),rfl,b⟩,a.project,b.project⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩

end JsProof.Test262.TypedRABOffset

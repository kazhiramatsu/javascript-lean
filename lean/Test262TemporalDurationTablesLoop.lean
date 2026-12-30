import Test262TemporalDurationTablesCase

/-!
Evaluate the table literal once and consume the pairs in order.
Both the element reads and the terminating length read are required.
Fresh allocations during each visit preserve every remaining row.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site} {i j fn : ObjectId}
  {d : Duration} {x y : Payload} {v : V} {a : Source} {row : Row} {sub : Bool}
variable {ans : Expect} {ys : List Row}

inductive Loop (strict : Bool) (r : Realm) (i : ObjectId) (x : Payload) (sub : Bool) (ans : Expect) (a n : Nat) :
    World S → Nat → List Row → List V → World S → Prop where
  | done {z} : IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict r i x sub ans a n z n [] [] z
  | more {z b c off y rows elem xs} :
      IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      off < n → IntrinsicOwn.Reads z.heap a (Assign.indexKey off) elem →
      Visit strict r i x sub ans y elem z b → Loop strict r i x sub ans a n b (off+1) rows xs c →
      Loop strict r i x sub ans a n z off (y::rows) (elem::xs) c

theorem loop (strict : Bool) {vs a n off} (h : Context r fn i x sub w)
    (items : Available w a n off vs) (loaded : Loaded r fn w ys vs)
    (checks : ys.all (accepted x sub ans) = true) :
    ∃ t, Loop strict r i x sub ans a n w off ys vs t ∧ w.extendsHeap t := by
  induction ys generalizing vs w off with
  | nil =>
    cases loaded
    have done : off = n := items.1
    rw [done]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row ys ih =>
    cases loaded with
    | @more _ _ _ xs one rest =>
      rw [List.all_cons,Bool.and_eq_true] at checks
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      obtain ⟨u,head,ext⟩ := visit strict h one checks.1
      obtain ⟨t,tail,more⟩ := ih (h.keep ext) (items.next ext) (rest.later ext) checks.2
      have lt : off < n := by
        have size : off + (xs.length+1) = n := items.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more len lt (get 0 _ rfl) head tail,World.append ext more⟩


def Ran (strict : Bool) (r : Realm) (fn i : ObjectId) (x : Payload) (sub : Bool)
    (name : String) (tab : Table) (w t : World S) :=
  ∃ vs z a b, Pairs r fn w tab.rows vs z ∧ TemporalTypes.Literal r z vs a b ∧
    Bound strict name (.object a) ∧ Loop strict r i x sub tab.answer a vs.length b 0 tab.rows vs t

theorem ran (strict : Bool) (name : String) {helper tab} (h : Context r fn i x sub w)
    (ok : table helper x sub tab = true) :
    ∃ t, Ran strict r fn i x sub name tab w t ∧ w.extendsHeap t := by
  obtain ⟨size,go⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,small⟩ := of_decide_eq_true size
  obtain ⟨vs,z,made,len,wz,loaded⟩ := TemporalDurationLimit.pairs r fn w tab.rows
  have limit : vs.length ≤ Arrays.maxLength := len.symm ▸ small
  obtain ⟨a,b,lit,items,zb⟩ := TemporalTypes.literal r z limit
  have wb := World.append wz zb
  obtain ⟨t,run,bt⟩ := loop strict (h.keep wb) items (loaded _ zb) go
  exact ⟨t,⟨vs,z,a,b,made,lit,bound _ _ _,run⟩,World.append wb bt⟩

end JsProof.Test262.TemporalDurationTables

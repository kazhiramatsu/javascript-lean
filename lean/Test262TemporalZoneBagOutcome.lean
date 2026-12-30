import Test262TemporalZoneBagResult
import Test262TemporalTransferInvoke

/-!
Construct a fresh zoned value before converting a trailing comparator
argument. A rejected first argument skips that step altogether.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point}

theorem present {α : Type} {o : Option α} (ok : o.isSome = true) : ∃ x, o = some x := by
  cases o with
  | none => cases ok
  | some x => exact ⟨x,rfl⟩

theorem returned (j : ObjectId) (s : Bool) (h : State r k w)
    (ok : outcome k b a x z = true) :
    ∃ t, Returned j s a.reversed x z (a.civil.ns z) r w t k b a.goal ∧ w.extendsHeap t := by
  cases a with
  | mk d rev g =>
    cases k <;> cases b <;> cases g <;> try cases (show false = true from ok)
    · exact ⟨_,.label (TemporalTransfer.bound _ _ _) (of_decide_eq_true ok) rfl,World.unchanged _⟩
    · exact ⟨_,.zero (TemporalTransfer.bound _ _ _) (of_decide_eq_true ok) rfl,World.unchanged _⟩
    · exact ⟨_,.compared (range _ _ _) rfl,World.unchanged _⟩
    · have eq := of_decide_eq_true ok
      exact ⟨_,.equal eq.1 eq.2 rfl,World.unchanged _⟩
    all_goals
      unfold outcome at ok
      dsimp only at ok
      first
      | obtain ⟨dur,hit,yes⟩ := TemporalTransfer.some_hit ok
        obtain ⟨t,res,ext⟩ := measure h hit (g := .blank) (.inr ⟨rfl,yes⟩)
        exact ⟨_,.distance (by decide) res,ext⟩
      | obtain ⟨dur,hit⟩ := present ok
        obtain ⟨t,res,ext⟩ := measure h hit (g := .completes) (.inl rfl)
        exact ⟨_,.distance (by decide) res,ext⟩

def first (k : Kind) (a : Item) := decide (k = .compare) && a.reversed
def last (k : Kind) (a : Item) := decide (k = .compare) && !a.reversed

def Finish (s : Bool) (r : Realm) (k : Kind) (b : Option Point) (i : ObjectId)
    (a : Item) (x : Text) (w t : World S) : ZoneString.Verdict → Prop
  | .invalid _ => a.goal = .raises ∧ TemporalInvalid.Caught r w t
  | .valid z => ∃ j v u, Allocated r w (a.civil.ns z) z j v ∧
    Copy r b i (last k a) v u ∧ Returned j s a.reversed x z (a.civil.ns z) r u t k b a.goal

theorem finish (s : Bool) (h : State r k w) (peer : Peer r w b i)
    (good : setup k b = true) {v} (ok : passed k b a x v = true) :
    ∃ t, Finish s r k b i a x w t v ∧ w.extendsHeap t := by
  unfold passed at ok
  obtain ⟨valid,hit⟩ := Bool.and_eq_true_iff.mp ok
  cases v with
  | invalid why =>
    have expected : a.goal = .raises := by
      cases e : a.goal <;> rw [e] at hit <;> first | rfl | cases hit
    obtain ⟨t,caught,ext⟩ := TemporalInvalid.caught h.active
    exact ⟨_,⟨expected,caught⟩,ext⟩
  | valid z =>
    unfold allowed at valid
    obtain ⟨j,u,c,wu⟩ := allocate h z (n := a.civil.ns z) (Bool.and_eq_true_iff.mp valid).2
    obtain ⟨q,cp,uq⟩ := copy (h.later wu) (peer.later wu) good (last k a)
      (fun yes => of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)
    have wq := World.append wu uq
    obtain ⟨t,res,ext⟩ := returned j s (h.later wq) (b := b) (a := a) (x := x) (z := z) hit
    exact ⟨_,⟨j,u,q,c,cp,res⟩,World.append wq ext⟩

end JsProof.Test262.TemporalZoneBag

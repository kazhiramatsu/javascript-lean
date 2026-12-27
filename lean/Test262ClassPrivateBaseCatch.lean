import Test262ClassPrivateBasePrepare

/-!
TypeError is an internal completion until caught. Materialize it with
the intrinsic TypeError prototype. Check the ordinary instanceof path
before creating the distinct Test262Error that assert.throws observes.
The three increments have exact IEEE 754 values within the guarded band.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def inc (n : Nat) : Option Nat := do
  guard (decide (n < 2^53))
  return n + 1

def Increments (n k : Nat) := n < 2^53 ∧ k = n+1

def materialize (h : World) := (h.allocate {prototype := some 1}).2

def found : Found := ⟨0,.data (.object 1) false false false⟩

def isInstance (h : World) : Option Unit := do
  let t := materialize h
  guard (decide (search t 0 Classes.prototypeKey t.nodes.length = some (some found)))
  guard (decide (Lineage.contains t h.nodes.length 1 = some true))

def Caught (h : World) :=
  let t := materialize h
  search t 0 Classes.prototypeKey t.nodes.length = some (some found) ∧
    Lineage.contains t h.nodes.length 1 = some true

def raise (h : World) : Option World := do
  let (.throwValue e,t) := Classes.throwHarness (materialize h) [] | none
  guard (Classes.isHarnessError t (.throwValue e))
  return t

def Raised (h t : World) :=
  ∃ e, Classes.throwHarness (materialize h) [] = (.throwValue e,t) ∧
    Classes.HarnessException t (.throwValue e)

variable {n k : Nat} {h t : World}

theorem inc_iff : inc n = some k ↔ Increments n k := by
  constructor
  · intro ok
    obtain ⟨_,checked,done⟩ := unpack ok
    cases done
    exact ⟨of_decide_eq_true (guarded checked),rfl⟩
  · rintro ⟨small,rfl⟩
    rw [inc,decide_eq_true small];rfl

theorem Increments.exact (step : Increments n k) :
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    (Number.ofNat k).finiteUnits = some (false,n*2^1074 + 2^1074) := by
  rcases step with ⟨small,rfl⟩
  exact ⟨Number.natural_exact (Nat.le_of_lt small),
    by rw [Number.natural_exact (show n+1 ≤ 2^53 from small), Nat.succ_mul]⟩

theorem instance_iff : isInstance h = some () ↔ Caught h := by
  constructor
  · intro ok
    obtain ⟨_,checked,done⟩ := unpack ok
    exact ⟨of_decide_eq_true (guarded checked),of_decide_eq_true (guarded done)⟩
  · rintro ⟨hit,yes⟩
    rw [isInstance]
    dsimp only
    rw [decide_eq_true hit,decide_eq_true yes];rfl

theorem Caught.instanceof (c : Caught h) :
    let t := materialize h
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some {prototype := some 1} ∧
      (∀ call, get call t 0 Classes.prototypeKey (.object 0) t.nodes.length =
        some (.normal (.object 1),t)) ∧ Reach t h.nodes.length 1 := by
  refine ⟨h.allocate_fresh {prototype := some 1},h.node_allocate _,?_,
    (Lineage.contains_iff c.2).mp rfl⟩
  intro call
  rw [Objects.get,c.1];rfl

theorem raise_iff : raise h = some t ↔ Raised h t := by
  constructor
  · intro ok
    rw [raise] at ok
    split at ok
    · rename_i e u made
      obtain ⟨_,checked,done⟩ := unpack ok
      cases done
      exact ⟨_,made,(Classes.recognized_iff _ _).mp (guarded checked)⟩
    · cases ok
  · rintro ⟨e,made,observed⟩
    rw [raise,made]
    dsimp only
    rw [(Classes.recognized_iff _ _).mpr observed];rfl

theorem Raised.kept (observed : Raised h t) (a : Address) :
    Classes.findSlot t a = Classes.findSlot h a := by
  obtain ⟨_,made,_⟩ := observed
  obtain ⟨_,_,_,_,_,_,eq,_,_,_,_,slots⟩ := Classes.throw_fresh (materialize h) []
  rw [made] at eq
  cases eq
  exact slots a
end JsProof.Test262.ClassPrivateBase

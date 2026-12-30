import ObjectIntlLocaleLegacyTail
import ObjectIntlLocaleLikelyHeap

/-!
All seven combinations of print, maximize and minimize on a preserved
receiver. Every language table agreeing on the candidate lookups of the
canonical starting tag induces the same chain answers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLegacy
open LocaleDirection (Tag Prepared)
open LocaleLikely (Table Input Canonical Agrees add Complete sample maximize minimize)
open Options (ascii)

structure Row where
  input : Input
  ordinary : String
  maximal : Option String
  deriving DecidableEq, Repr, Lean.ToExpr

def Row.start (r : Row) := r.input.canonical.base
def Row.large (r : Row) := r.maximal.getD r.ordinary

def complete (t : Tag) :=
  (add sample t).all fun m =>
    decide (m.language ≠ "und" ∧ m.writing ≠ "Zzzz" ∧ m.region ≠ "ZZ")

def Row.ready (r : Row) := r.input.spelling.accepted && complete r.start &&
  decide (r.input.canonical.tail = "") &&
  decide (r.start.name = r.ordinary) &&
  decide ((maximize sample r.start).name = r.large) &&
  decide ((minimize sample r.start).name = r.ordinary)

def observations (d : Table) (t : Tag) : List String :=
  [t.name,
    (maximize d t).name,(maximize d (maximize d t)).name,
    (minimize d t).name,(minimize d (minimize d t)).name,
    (minimize d (maximize d t)).name,(maximize d (minimize d t)).name]

def comparison (normal large small : String) := [normal,large,large,small,small,small,large]

structure Basic (d : Table) (r : Row) : Prop where
  ready : ∀ (S : Type) proto (h : Heap S), Prepared r.input.spelling proto h
  removed : r.input.canonical.tail = ""
  printed : r.start.name = r.ordinary
  grown : (maximize d r.start).name = r.large
  shrunk : (minimize d r.start).name = r.ordinary
  chain : observations d r.start = comparison r.ordinary r.large r.ordinary

theorem basic {r : Row} (ok : r.ready = true) {d} (same : Agrees d r.start) :
    Basic d r := by
  rw [Row.ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨init,finish⟩,removed⟩,printed⟩,large⟩,small⟩ := ok
  have valid : ∀ m, add d r.start = some m → Complete m := by
    intro m hit
    rw [LocaleLikely.sameAdd same.1] at hit
    rw [complete,hit] at finish
    unfold Complete
    exact of_decide_eq_true finish
  have grow : (maximize d r.start).name = r.large := by
    rw [show maximize d r.start = maximize sample r.start from LocaleLikely.sameOp same .maximum]
    exact large
  have shrink : (minimize d r.start).name = r.ordinary := by
    rw [show minimize d r.start = minimize sample r.start from LocaleLikely.sameOp same .minimum]
    exact small
  refine ⟨fun _ _ _ => LocaleDirection.prepared init _ _,removed,printed,grow,shrink,?_⟩
  obtain ⟨gg,gs,sg,ss⟩ := LocaleLikely.repeated d r.start valid
  rw [observations,gg,gs,sg,ss,printed,grow,shrink]
  rfl

def extraTag (r : Row) (v : String) : Tag :=
  ⟨r.input.text ++ "-" ++ v,none,none⟩

def withSuffix (v : String) (name : String) := ascii name ++ (45 :: ascii v)

def extraOk (r : Row) (v : String) :=
  (extraTag r v).accepted &&
    decide (ascii (extraTag r v).name = withSuffix v r.input.text) &&
    decide (actual (ascii r.ordinary) (ascii v) = withSuffix v r.ordinary) &&
    decide (actual (ascii r.large) (ascii v) = withSuffix v r.large)

def projection (d : Table) (t : Tag) (v : String) :=
  (observations d t).map (withSuffix v)

def projectedAnswer (r : Row) (d : Table) (v : String) :=
  let ordinary := ascii r.ordinary
  let max := strip (ascii (maximize d r.start).name ++ priv)
  let min := strip (ascii (minimize d r.start).name ++ priv)
  let word := ascii v
  let replace := fun s => actual s word
  [ordinary,max,max,min,min,min,max].map replace

theorem extra {r d v} (ok : extraOk r v = true) (base : Basic d r) :
    (∀ (S : Type) proto (h : Heap S), Prepared (extraTag r v) proto h) ∧
    ascii (extraTag r v).name = withSuffix v r.input.text ∧
    projection d r.start v = projectedAnswer r d v := by
  rw [extraOk,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨fun _ _ _ => LocaleDirection.prepared ok.1.1.1 _ _,ok.1.1.2,?_⟩
  unfold projection projectedAnswer
  dsimp only
  rw [private_removed,private_removed,base.grown,base.shrunk,base.chain]
  dsimp only [comparison,List.map]
  rw [ok.1.2,ok.2]

end JsProof.Objects.Intl.LocaleLegacy

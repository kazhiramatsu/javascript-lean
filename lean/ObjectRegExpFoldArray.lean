import ObjectRegExpFoldSpan

/-! RegExpBuiltinExec records an ordered result and returns an array
with exactly one text element. Numeric keys and length are proved
from the ordinary allocation at any initial heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.RegExpRunPlus
open Values (Text)
open RegExpSimple (Edition fold compiled)
open RegExpUnicode (points units)
open Strings.Iteration (split)
open RegExpCore (array)
open RegExpUnicode (offset locate)

theorem forward (book : RegExpUnicode.Edition) (xs : Text) :
    RegExpUnicode.forward (some (restored book xs)) = true := by
  have eq : offset (split (subject xs)) (locate (split (subject xs)) 0) = 0 := by
    rw [zero]; rfl
  unfold restored RegExpUnicode.result
  dsimp only [RegExpUnicode.forward]
  rw [RegExpUnicode.aligned eq]
  apply decide_eq_true
  change offset (split (subject xs)) 1 ≤ offset (split (subject xs)) (1+xs.length)
  rw [RegExpUnicode.offset_add]
  exact Nat.le_add_right _ _

theorem size (xs : Text) (v : Scalars xs) (count : xs.length ≤ 16) :
    Text.Representable (subject xs) := by
  obtain ⟨_,text,bound⟩ := roundtrip (sentinels v)
  refine ⟨text,Nat.le_trans bound ?_⟩
  rw [delimit,List.length_cons,List.length_append]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ
    (Nat.add_le_add_right count [62].length))) (by decide)

theorem checked (ok : Text.Valid s) : RegExpUnicode.checked s = true := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (ok _ (.head _)),ih (fun n mem => ok _ (.tail _ mem))⟩

theorem allowed (v : Scalars xs) (count : xs.length ≤ 16) :
    RegExpUnicode.allowed (pattern e c xs) (subject xs) = true :=
  Bool.and_eq_true_iff.mpr ⟨checked (size _ v count).1,
    decide_eq_true ⟨(size _ v count).2,show 0 < Arrays.maxLength by decide,rfl⟩⟩

variable {S : Type}

def allocation (book : RegExpUnicode.Edition) (proto : ObjectId) (xs : Text) (h : Heap S) :=
  h.allocate (array proto (subject xs) 0 (restored book xs))

theorem publish (book : RegExpUnicode.Edition) (ops : RegExpUnit.Ops S)
    (h : Heap S) (i : ObjectId) (v : Values.Number)
    (ok : Matches e c (c :: cs)) (valid : Scalars (c :: cs)) :
    let (j,t) := allocation book ops.arrayPrototype (c :: cs) h
    RegExpUnicode.publish book ops (pattern e c (c :: cs)) (subject (c :: cs)) i v h =
      some (.normal (some j),t) := by
  dsimp only [RegExpUnicode.publish]
  rw [RegExpUnicode.search_iff.mpr (matched ok valid _ v),ite_eq_left (forward _ _)]
  rfl

theorem compare (book : RegExpUnicode.Edition) (proto : ObjectId) (h : Heap S)
    (v : Scalars xs) :
    let (j,t) := allocation book proto xs h
    h.node j = none ∧ ∃ o, t.node j = some o ∧
      o.own Assign.lengthKey = some (Arrays.lengthDesc 1 true) ∧
      o.own RegExpExec.zeroKey = some (.fresh (.primitive (.text (units xs)))) := by
  have cells := RegExpCore.entries (show 0 < Arrays.maxLength by decide)
    proto (subject xs) (restored book xs)
  have member := cells.full
  rw [interval _ v] at member
  let o := array proto (subject xs) 0 (restored book xs)
  exact ⟨h.allocate_fresh o,o,h.node_allocate o,cells.length,member⟩

end JsProof.Objects.RegExpRunPlus

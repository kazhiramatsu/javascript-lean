import Test262DateValueSlot
import Test262DateExpr

/-!
The host supplies UTC. A finite time has a zero offset in this realm.
Both reads target the same receiver. The helper arithmetic stays in
the exact binary64 integer range. Strict equality decides the branch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateRelative
open Objects Objects.Dates
open DateValueSlot (Ready)
open DateExpr (Evaluated)

def multiply : DateExpr.Expr := ⟨.literal 0,[(.mul,.literal 60000)]⟩
def subtract (n : Int) : DateExpr.Expr := ⟨.literal n,[(.sub,.literal 0)]⟩

theorem scaled : Evaluated [] multiply 0 :=
  DateExpr.evaluated (by rfl)

theorem relative {n} (small : exact n = true) : Evaluated [] (subtract n) n := by
  refine ⟨n,?_,?_⟩
  · change (if exact n then some n else none) = some n
    rw [small]; rfl
  · change DateExpr.Steps [] n [(.sub,.literal 0)] n
    refine .step (b := 0) rfl ?_ ?_
    · rw [DateExpr.Op.result,Int.sub_zero];exact small
    · rw [DateExpr.Op.result,Int.sub_zero]; exact .done

theorem bounded {n} (small : exact n = true) : n.natAbs ≤ 2^53 := by
  have h := of_decide_eq_true small
  cases n with
  | ofNat k =>
    exact Nat.le_trans (Int.ofNat_le.mp h.2) (by decide : 9007199254740991 ≤ 2^53)
  | negSucc k =>
    have low : -Int.ofNat 9007199254740991 ≤ -Int.ofNat (k+1) := h.1
    exact Nat.le_trans (Int.ofNat_le.mp (Int.le_of_neg_le_neg low)) (by decide)

theorem compares {n x : Int} (a : exact n = true) (b : exact x = true) :
    (Values.Number.ofInt n).strictEqual (.ofInt x) = true ↔ n = x :=
  Values.Number.strict_int_iff (bounded a) (bounded b)

variable {r : DateRealm.Realm} {i f : ObjectId} {w : World S} {n x : Int}

structure Returned (r : DateRealm.Realm) (f : ObjectId) (w : World S) (i : ObjectId)
    (n x : Int) : Prop where
  actual : DateValueSlot.ValueRead r f w i (.finite n)
  offset : DateRealm.Resolved r .offset w i
  readUTC : ReadUTC .offset (.finite n) (.finite 0)
  scaled : Evaluated [] multiply 0
  localTime : Evaluated [] (subtract n) n
  equal : (Values.Number.ofInt n).strictEqual (.ofInt x) = true

theorem returned (pre : Ready r f w) (obj : DateRealm.Holds r w i (.finite n))
    (small : exact n = true) (same : n = x) : Returned r f w i n x := by
  cases same
  exact ⟨DateValueSlot.read pre obj,DateRealm.resolved pre.active obj,.offset,
    scaled,relative small,(compares small small).mpr rfl⟩

end JsProof.Test262.DateRelative

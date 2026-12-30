import Test262DateInvalidLimitTable

/-! Counted loop with a cached length. Each callback-free visit uses
the array at the time of the indexed Get and checks all three values
against their parsed expectations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidLimit
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateInvalidISO (Active Clock Invalidated Observed realm initial ready allowed)
set_option exponentiation.threshold 4096

structure Claims where
  store : Number
  time : Number
  value : Number
  deriving Lean.ToExpr

def Claims.accepts (c : Claims) :=
  Number.nan.sameValue c.store && Number.nan.sameValue c.time && Number.nan.sameValue c.value

structure Checks (c : Claims) (w : World Unit) (i : ObjectId) : Prop where
  read : Observed w i
  stored : Epoch.invalid.value = ClipWrite.arg c.store
  time : enter w (.object i) [] (getter .getTime) = some (.normal .invalid,w) ∧
    Epoch.invalid.value = ClipWrite.arg c.time
  value : DateValueSlot.invoke w i = some (ClipWrite.arg c.value,w)

theorem checks {c : Claims} {w i} (seen : Observed w i) (h : c.accepts = true) :
    Checks c w i := by
  rw [Claims.accepts,Bool.and_eq_true,Bool.and_eq_true,
    Number.sameValue_iff,Number.sameValue_iff,Number.sameValue_iff] at h
  exact ⟨seen,seen.setValue.trans (congrArg ClipWrite.arg h.1.1),⟨seen.time,
    seen.setValue.trans (congrArg ClipWrite.arg h.1.2)⟩,by rw [← h.2];exact seen.primitive⟩

inductive Loop (ns : List Number) (tick : Clock) (c : Claims) :
    Nat → World Unit → List Number → World Unit → Prop where
  | stop : i = ns.length → (Number.ofNat i).lt (.ofNat ns.length) = false → Loop ns tick c i w [] w
  | next : (Number.ofNat i).lt (.ofNat ns.length) = true →
      IntrinsicOwn.Reads (DateInvalidISO.fresh w (tick i)).heap arrayId
        (Assign.indexKey i) (ClipWrite.arg x) →
      Invalidated w (tick i) x t → Checks c t w.heap.nodes.length →
      Increment i → Loop ns tick c (i+1) t xs u → Loop ns tick c i w (x::xs) u

variable {ns tail : List Number} {w t : World Unit} {tick : Clock} {i : Nat} {c : Claims}

theorem Loop.frame (proof : Loop ns tick c i w tail t) : w.extendsHeap t := by
  induction proof with
  | stop => exact ⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩
  | next _ _ inv _ _ _ ih => exact World.append inv.kept ih

theorem loop (clock : Clock) (present : Present ns w) (active : Active w)
    (cursor : Cursor ns i tail) (invalid : allowed tail = true) (claims : c.accepts = true) :
    ∃ u, Loop ns clock c i w tail u := by
  induction tail generalizing w i with
  | nil =>
    have endIndex : i = ns.length := cursor.length
    have exactLength : ns.length ≤ 2^53 := Nat.le_trans present.small (by decide)
    refine ⟨w,.stop endIndex ?_⟩
    rw [endIndex,Number.natural_lt exactLength exactLength,decide_eq_false (Nat.lt_irrefl _)]
  | cons x xs ih =>
    rw [DateInvalidISO.allowed,Bool.and_eq_true,decide_eq_true_eq] at invalid
    have inv := DateInvalidISO.invalidate active (clock i) invalid.1
    obtain ⟨test,step⟩ := cursor.guard present
    have read := cursor.element (present.keep inv.construct.extendsOld)
    obtain ⟨u,rest⟩ := ih (present.keep inv.kept) (active.keep inv.kept) cursor.next invalid.2
    exact ⟨u,.next test read inv (checks (inv.observe active) claims) step rest⟩

end JsProof.Test262.DateInvalidLimit

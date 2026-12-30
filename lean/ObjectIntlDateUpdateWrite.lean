import ObjectIntlDateUpdate

/-!
The read and numeric edit occur in an arbitrary heap containing the two distinct Dates. A successful setDate stores the clipped time even when it becomes NaN. The untouched Date and ordinary properties survive the edit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateUpdate
open Dates (Epoch World Update)
variable {S : Type} {w : World S} {s : Sample} {i j : ObjectId}

def args (s : Sample) := [s.argument.value]
def updated (w : World S) (i : ObjectId) (s : Sample) := w.put i s.edited

structure Executed (w : World S) (i j : ObjectId) (s : Sample) : Prop where
  read : Dates.enter w (.object j) [] (Dates.getter (.get false .date)) =
    some (.normal (.finite (Int.ofNat s.day)),w)
  date : Dates.ReadUTC (.get false .date) (.finite s.y) (.finite (Int.ofNat s.day))
  next : Successor s.day
  decision : Update (.set false .date) Dates.numeric w i (args s) (.normal s.edited) (updated w i s)
  invocation : Dates.enter w (.object i) (args s) (Dates.setter (.set false .date) Dates.numeric) =
    some (.normal s.edited,updated w i s)
  current : (updated w i s).internal i = some s.edited
  retained : (updated w i s).internal j = some (.finite s.y)
  properties : (updated w i s).heap = w.heap
  preserved : ∀ k, k ≠ i → (updated w i s).internal k = w.internal k

theorem executed (ok : Readings s) (different : j ≠ i)
    (x : w.internal i = some (.finite s.x)) (y : w.internal j = some (.finite s.y)) :
    Executed w i j s := by
  have getter := Dates.same_heap y ok.get
  have small : s.argument.safe = true :=
    decide_eq_true (show s.day+1 ≤ 2^53 from Nat.le_trans (Nat.succ_le_succ ok.small) (by decide))
  have positive : (Dates.Method.set false .date).arity ≠ 0 := by decide
  have invoke : Update (.set false .date) Dates.numeric w i (args s)
      (.normal s.edited) (updated w i s) :=
    .normal x positive (Dates.single positive (Dates.numeric_exact small w)) (edit ok)
  exact ⟨getter.1,getter.2,successor ok.small,invoke,invoke.run,w.put_here _ _,
    (w.put_other different _).trans y,rfl,fun _ ne => w.put_other ne _⟩

theorem Executed.unique {result : Objects.Completion Epoch} {t : World S}
    (h : Executed w i j s) (alt : Update (.set false .date) Dates.numeric w i (args s) result t) :
    result = .normal s.edited ∧ t = updated w i s := alt.unique h.decision

theorem success (bound : (Epoch.finite s.after).Valid) : s.edited = .finite s.after :=
  ite_eq_left bound

theorem outside (bound : ¬ (Epoch.finite s.after).Valid) : s.edited = .invalid :=
  ite_eq_right bound

end JsProof.Objects.Intl.DateUpdate

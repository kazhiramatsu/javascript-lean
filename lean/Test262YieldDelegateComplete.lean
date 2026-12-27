import Test262YieldDelegate

/-!
Completeness and determinism for the restricted Script transition system. Neither omission of a host result nor exhaustion of an arbitrary evaluator budget can certify a Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

theorem repack {m : Option α} {k : α → Option β} {r x}
    (left : m = some x) (right : k x = some r) : (m >>= k) = some r := by
  rw [left]
  exact right

theorem Delivery.execute {h l r} (d : Delivery h l r) : Launch.execute h l = some r := by
  cases d with
  | bypass chosen => rw [Launch.execute,chosen]; rfl
  | failed chosen endState =>
    rw [Launch.execute,chosen]
    exact repack endState rfl
  | delegated chosen ran endState =>
    rw [Launch.execute,chosen]
    refine repack (transact_iff.mpr ran) ?_
    exact repack endState rfl

theorem request_iff {h n r} : Next.invoke h n = some r ↔ Requested h n r := by
  refine ⟨requested,?_⟩
  rintro ⟨l,prepared,ran⟩
  rw [Next.invoke]
  exact repack prepared ran.execute

theorem step_iff {h i r} : perform h i = some r ↔ Step h i r := by
  refine ⟨step_sound,?_⟩
  intro step
  cases step with
  | basic ran => rw [perform]; exact repack ran rfl
  | request invoked received =>
    rw [perform]
    refine repack (request_iff.mpr invoked) ?_
    exact repack received rfl
  | @same a b x y t r left right eq =>
    rw [perform]
    refine repack left ?_
    refine repack right ?_
    have yes := (Test262.Properties.same_iff x y).mpr eq
    have checked : (guard (Test262.Properties.same x y) : Option Unit) = some () := by
      rw [yes]; rfl
    exact repack checked rfl

theorem run_iff {h cs r} : run h cs = some r ↔ Ran h cs r := by
  refine ⟨run_sound,?_⟩
  intro ran
  induction ran with
  | nil => rfl
  | cons step _ ih =>
    rw [run]
    refine repack (step_iff.mpr step) ?_
    exact repack ih rfl

theorem Ran.unique {h cs r s} (a : Ran h cs r) (b : Ran h cs s) : r = s :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  refine ⟨success,?_⟩
  rintro ⟨h,r,init,ran,seen⟩
  have yes : p.execute = some r := by
    rw [Program.execute]
    refine repack init ?_
    refine repack (run_iff.mpr ran) ?_
    have accepted : (guard (observed r.1) : Option Unit) = some () := by
      rw [seen]; rfl
    exact repack accepted rfl
  rw [Program.check,yes]; rfl
end JsProof.Test262.YieldDelegate

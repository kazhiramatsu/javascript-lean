import FlowAsyncFromResult

/-! An existing forwarding promise receives the subject's reaction.
The final listener observes that forwarding promise, with a new
capability. Both registrations must succeed, in this order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

def notify (src dst : Nat) (read final : K) : Command K S :=
  (on src dst read).bind fun _ => attach dst final

theorem notify_eq (s : Machine K S) (src dst : Nat) (read final : K)
    {listen : Machine K S → Nat → Nat → K → Option (Machine K S)}
    (listen_eq : ∀ t x y k, store (on x y k) t = listen t x y k) :
    store (notify src dst read final) s = (do
      let u ← listen s src dst read
      let (_,v) ← u.link dst final
      return v) := by
  rw [notify]
  apply Flow.Linear.store_after (listen_eq _ _ _ _)
  intro; exact attach_eq _ _ _

theorem notify_via (s : Machine K S) (src dst : Nat) (read final : K)
    {listen : Machine K S → Nat → Nat → K → Option (Machine K S)}
    {report : Machine K S → Nat → K → Option (Machine K S)}
    (listen_eq : ∀ t x y k, store (on x y k) t = listen t x y k)
    (report_eq : ∀ t id k, store (attach id k) t = report t id k) :
    store (notify src dst read final) s = (do
      let u ← listen s src dst read
      report u dst final) := by
  rw [notify]
  apply Flow.Linear.store_after (listen_eq _ _ _ _)
  intro; exact report_eq _ _ _

end JsProof.Test262.FromSyncComposition

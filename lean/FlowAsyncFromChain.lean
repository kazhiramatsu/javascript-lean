import FlowAsyncFromJobs

/-! Subscribing to a result does not run its continuation. The second
registration observes the first handler's result promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

def attach (src : Nat) (k : K) : Command K S :=
  (link src k).bind fun _ => .done ()

def chain (src : Nat) (a b : K) : Command K S :=
  (link src a).bind fun next => attach next b

theorem attach_eq (s : Machine K S) (src : Nat) (k : K) :
    store (attach src k) s = do
      let (_,t) ← s.link src k
      return t := by
  rw [attach,store_bind,link_eq]
  cases s.link src k <;> rfl

theorem chain_eq (s : Machine K S) (src : Nat) (a b : K) :
    store (chain src a b) s = do
      let (later,t) ← s.link src a
      let (_,u) ← t.link later b
      return u := by
  rw [chain,store_bind,link_eq]
  cases s.link src a with
  | none => rfl
  | some p => exact attach_eq _ _ _

def followed (g : AsyncFromSync.Generator) (q : Request) (a b : K) (dst : Nat)
    (r : Async.Outcome) : Command K S :=
  (request g q).bind fun id => (chain id a b).bind fun _ => settle dst r

theorem followed_eq (g : AsyncFromSync.Generator) (q : Request) (a b : K) (dst : Nat)
    (r : Async.Outcome) (s : Machine K S) :
    store (followed g q a b dst r) s = (do
      let (id,t) ← s.request g q
      let u ← store (chain id a b) t
      u.settle dst r) := by
  rw [followed,store_bind,request_eq]
  cases s.request g q with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then]
    cases store (chain p.1 a b) p.2 with
    | none => rfl
    | some => exact settle_eq _ _ _

end JsProof.Test262.FromSyncComposition

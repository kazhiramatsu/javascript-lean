import Test262DynamicErroredHelper
import Test262DynamicStreamsPort
import Test262DynamicActiveRequest

/-!
The successfully linked dependency rejects its single top-level evaluation promise. Successful host resolution returns that same module record. Subscription to the cached rejection does not repeat the body. Each import still has a distinct address in the caller's task table. The forwarded reaction projects to the helper's local promise slot 1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Values
open Async (Outcome)
open DynamicActive (Batch Tasks)
open Objects.Assign (bind_some_iff)

structure Cache where
  saved : Option Failure := none
  top : Tasks := {}
  evaluations : Nat := 0
  deriving Repr

def enter (body : Option Failure) (c : Cache) : Option Cache :=
  match c.saved with
  | some _ => some c
  | none => do
    let e := c.top.alloc
    let f ← body
    return ⟨some f,← e.settle c.top.fresh f.outcome,c.evaluations+1⟩

-- A top-level rejection first has no handler. ContinueDynamicImport
-- subscribes to that evaluation promise and forwards the same reason.
def publish (body : Option Failure) (c : Cache) : Option (Cache × Failure × Outcome) := do
  let cached ← enter body c
  let f ← cached.saved
  let e ← cached.top.subscribe 0 ()
  let [((),out)] := e.queue | none
  return ({cached with top := {e with queue := []}},f,out)

def cached (f : Failure) : Cache :=
  ⟨some f,{(({} : Tasks).alloc.notify 0 [] f.outcome) with unhandled := []},1⟩

def atCount (f : Failure) : Nat → Cache
  | 0 => {}
  | _+1 => cached f

theorem first_rejection (f : Failure) :
    ∃ c, enter (some f) {} = some c ∧ c.top.unhandled = [0] ∧
      publish (some f) {} = some (cached f,f,f.outcome) :=
  ⟨_,rfl,rfl,rfl⟩

theorem unchanged (f : Failure) (body : Option Failure) :
    publish body (cached f) = some (cached f,f,f.outcome) ∧
    (cached f).top.lookup 0 = some (.settled f.outcome) ∧
    (cached f).top.queue = [] ∧ (cached f).top.unhandled = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem publication (f : Failure) (n : Nat) :
    publish (some f) (atCount f n) = some (cached f,f,f.outcome) := by
  cases n <;> rfl

def requests (path : Text) : Nat → List DynamicActive.Request
  | 0 => []
  | n+1 => requests path n ++ [⟨n,.literal path,path,[]⟩]

structure History (path : Text) (f : Failure) (n : Nat) (b : Batch) : Prop where
  requestsSent : b.requests = requests path n
  count : b.tasks.fresh = n
  idle : b.tasks.queue = []
  handled : b.tasks.unhandled = []
  identity : ∀ i, i < n → b.tasks.lookup i = some (.settled f.outcome)

theorem blank (path : Text) (f : Failure) : History path f 0 {} :=
  ⟨rfl,rfl,rfl,rfl,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

def forwardToHelper (b : Batch) (id : Nat) (r : Outcome) : Option (Batch × Outcome) := do
  let e ← DynamicStreams.rendezvous b.tasks id false () r
  let [((),out)] := e.queue | none
  return ({b with tasks := {e with queue := []}},out)

theorem History.increment {path f n b} (h : History path f n b) :
    ∃ t, forwardToHelper (DynamicActive.submit (.literal path) b).2 b.tasks.fresh f.outcome =
      some (t,f.outcome) ∧ History path f (n+1) t := by
  have clean : b.tasks.fresh ∉ b.tasks.alloc.unhandled := by
    change _ ∉ b.tasks.unhandled
    rw [h.handled]
    intro bad
    cases bad
  obtain ⟨e,run,d⟩ := DynamicStreams.delivery b.tasks.allocated clean
    (r := f.outcome) rfl false ()
  have jobs : e.queue = [((),f.outcome)] := by
    change e.queue = [] ++ [((),f.outcome)]
    exact d.queue.trans (congrArg (fun q => q ++ [((),f.outcome)]) h.idle)
  let t : Batch := ⟨{e with queue := []},
    b.requests ++ [⟨b.tasks.fresh,.literal path,path,[]⟩]⟩
  refine ⟨t,?_,?_,?_,rfl,d.quiet.trans h.handled,?_⟩
  · unfold forwardToHelper
    refine bind_some_iff.mpr ⟨e,run,?_⟩
    rw [jobs]; rfl
  · change b.requests ++ [⟨b.tasks.fresh,.literal path,path,[]⟩] = _
    rw [h.requestsSent,h.count,requests]
  · exact d.count.trans (congrArg Nat.succ h.count)
  · intro i lt
    rw [← h.count] at lt
    change e.lookup i = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | same
    · rw [d.keep i (Nat.ne_of_gt old),b.tasks.alloc_preserves i old]
      exact h.identity _ (h.count ▸ old)
    · subst i; exact d.result

end JsProof.Test262.DynamicErrored

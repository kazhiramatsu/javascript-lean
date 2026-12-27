import Test262DynamicErroredCache

/-!
Induction over every number of serialized import-and-check pairs. The ith assertion must finish before pair i+1 may start. On a valid input, every registry address is occupied by a distinct settled promise, all reasons refer to the one original Error, and exactly one terminal asyncTest notification is produced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Values
open Objects.Assign (bind_some_iff)
open ModuleDynamic (returned assertionFailed)

theorem rejected {message} (early : Bool) :
    ∃ report, throwsAsync (cause message).heap early (cause message).outcome = some report ∧
      Observed (cause message).outcome returned report := by
  have valid := (detects message).1
  have ok := (detects message).2.1
  obtain ⟨r,step,observed⟩ := assertion _ valid early (.object 11)
  change Observed (cause message).outcome
    (if accepts (cause message).heap (cause message).outcome then returned else assertionFailed) r
    at observed
  rw [ite_eq_left ok] at observed
  exact ⟨r,step,observed⟩

theorem fulfilled (message : Text) (early : Bool) :
    ∃ report, throwsAsync (cause message).heap early returned = some report ∧
      Observed returned assertionFailed report := by
  cases early <;> exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

structure Session where
  cache : Cache := {}
  calls : DynamicActive.Batch := {}
  deriving Repr

def turn (path : Text) (body : Option Failure) (s : Session) (early : Bool) :
    Option Session := do
  let (id,batch) ← DynamicActive.capability (.literal path) ⟨false,false⟩ s.calls
  let (cache,f,out) ← publish body s.cache
  let (calls,r) ← forwardToHelper batch id out
  let observed ← throwsAsync f.heap early r
  guard (observed.answer = returned)
  return ⟨cache,calls⟩

def series (path : Text) (body : Option Failure) (timing : Nat → Bool) : Nat → Option Session
  | 0 => some {}
  | n+1 => do turn path body (← series path body timing n) (timing n)

structure After (path message : Text) (timing : Nat → Bool) (n : Nat) (s : Session) : Prop where
  memo : s.cache = atCount (cause message) n
  registry : History path (cause message) n s.calls
  checks : ∀ i, i < n → ∃ report,
    throwsAsync (cause message).heap (timing i) (cause message).outcome = some report ∧
      Observed (cause message).outcome returned report

theorem series_ok (path message : Text) (timing : Nat → Bool) (n : Nat) :
    ∃ s, series path (some (cause message)) timing n = some s ∧ After path message timing n s := by
  induction n with
  | zero =>
    exact ⟨{},rfl,rfl,blank _ _,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ n ih =>
    obtain ⟨s,first,h⟩ := ih
    obtain ⟨t,step,history⟩ := h.registry.increment
    obtain ⟨report,check,pass⟩ := rejected (message := message) (timing n)
    refine ⟨⟨cached (cause message),t⟩,?_,rfl,history,fun i _ => rejected (timing i)⟩
    rw [series]
    refine bind_some_iff.mpr ⟨s,first,?_⟩
    unfold turn
    refine bind_some_iff.mpr ⟨_,DynamicActive.dispatched _ _ _,?_⟩
    rw [h.memo]
    refine bind_some_iff.mpr ⟨_,publication _ n,?_⟩
    refine bind_some_iff.mpr ⟨_,step,?_⟩
    refine bind_some_iff.mpr ⟨_,check,?_⟩
    rw [pass.reply]
    rfl

-- The successful async function ends with undefined. The fulfilled
-- handler supplied by asyncTest calls $DONE() exactly once.
def notify : Option (List (List Async.Value) × DynamicActive.Tasks) := do
  let e ← ({} : DynamicActive.Tasks).alloc.alloc.subscribe 0 ()
  let e ← e.settle 0 returned
  let [((),.fulfilled _)] := e.queue | none
  return ([[]],← {e with queue := []}.settle 1 returned)

structure Clean (path message : Text) (timing : Nat → Bool) (n : Nat) (s : Session) : Prop where
  after : After path message timing n s
  once : s.cache.evaluations = 1
  top : s.cache.top.lookup 0 = some (.settled (cause message).outcome)
  idle : s.cache.top.queue = [] ∧ s.cache.top.unhandled = []
  complete : ∃ t, notify = some ([[]],t) ∧ t.lookup 1 = some (.settled returned) ∧
    t.unhandled = [] ∧ t.queue = []

theorem complete_series {name message f} (step : evaluate name message = some f)
    (path : Text) (timing : Nat → Bool) (more : Nat) :
    ∃ s, series path (some f) timing (more+2) = some s ∧ Clean path message timing (more+2) s := by
  rw [evaluated_cause step]
  obtain ⟨s,run,post⟩ := series_ok path message timing (more+2)
  refine ⟨s,run,post,?_,?_,?_,⟨_,rfl,rfl,rfl,rfl⟩⟩ <;> rw [post.memo]
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩

theorem Clean.identical {path message timing n s} (h : Clean path message timing (n+2) s) :
    ∀ i j, i < n+2 → j < n+2 →
      s.calls.tasks.lookup i = s.calls.tasks.lookup j ∧
      s.calls.tasks.lookup j = some (.settled (.rejected (.object 11))) := by
  intro i j hi hj
  rw [h.after.registry.identity i hi,h.after.registry.identity j hj]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.DynamicErrored

import JModelIteratorProxyGet

/-!
Acquisition performs both observable gets before querying the target's lineage. The stored iterator remains the proxy and the wrapper is fresh in the post-get heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProxy
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey)
open Iteration
variable {S : Type}

def wrap (px : Proxies.Hooks S) (cfg : Config) (id : ObjectId) (next : V) :
    Code (Heap S) Handle :=
  (forward px cfg id).bind fun _ =>
    emit fun h => Iteration.From.wrap cfg h ⟨id,next⟩

theorem wrap_eq (px : Proxies.Hooks S) (cfg : Config) (id : ObjectId) (next : V) (h : Heap S) :
    effect (wrap px cfg id next) h = (do
      let _ ← Observed.forwarded px cfg h id
      return Iteration.From.wrap cfg h ⟨id,next⟩) := by
  rw [wrap,sequence,forward_eq]
  cases Observed.forwarded px cfg h id <;> rfl

def acquire (px : Proxies.Hooks S) (read : Trap S) (ops : Hooks S) (cfg : Config) (id : ObjectId) :
    Code (Heap S) Handle :=
  (proxyGet px read ops.call id (.symbol cfg.symbol) (.object id)).bind fun
    | .normal (.primitive .undef) =>
      (proxyGet px read ops.call id nextKey (.object id)).bind fun
        | .normal next => wrap px cfg id next
        | _ => .blocked "unexpected next getter failure"
    | _ => .blocked "expected an absent iterator method"

theorem acquire_eq {px : Proxies.Hooks S} {read : Trap S} (ok : Models px read)
    (ops : Hooks S) (cfg : Config) (id : ObjectId) (h : Heap S) :
    effect (acquire px read ops cfg id) h = Observed.acquire px ops cfg h id := by
  rw [acquire,sequence,get_eq ok,Observed.acquire]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | undef =>
        dsimp only
        rw [sequence,get_eq ok]
        apply continue_eq
        rintro ⟨b,u⟩
        cases b with
        | normal next => exact wrap_eq _ _ _ _ _
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem acquired {px : Proxies.Hooks S} {read : Trap S} {ops : Hooks S} {cfg : Config}
    {id : ObjectId} {h z : Heap S} {w : Handle} (ok : Models px read)
    (ran : Ends (acquire px read ops cfg id) h w z) :
    ∃ after next beforeWrap target,
      Ends (proxyGet px read ops.call id (.symbol cfg.symbol) (.object id)) h (.normal .undef) after ∧
      Ends (proxyGet px read ops.call id nextKey (.object id)) after (.normal next) beforeWrap ∧
      Observed.Forwarded px cfg beforeWrap id target ∧ beforeWrap.node w.id = none ∧
      z.node w.id = some {prototype := some cfg.wrapperProto} ∧ w.slot = some ⟨id,next⟩ := by
  rw [relation,Flow.Linear.runs_iff,acquire_eq ok] at ran
  obtain ⟨after,next,beforeWrap,target,first,second,path,made⟩ := Observed.acquired ran
  refine ⟨after,next,beforeWrap,target,?_,?_,path,?_⟩
  · rw [relation,Flow.Linear.runs_iff,get_eq ok]; exact first
  · rw [relation,Flow.Linear.runs_iff,get_eq ok]; exact second
  · cases made
    exact ⟨beforeWrap.allocate_fresh {prototype := some cfg.wrapperProto},
      beforeWrap.node_allocate {prototype := some cfg.wrapperProto},rfl⟩

end JsProof.JSCert.Registered.IteratorProxy

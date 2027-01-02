import JModelModuleHandledThen
import JModelModuleNativePromise
import Test262DynamicIndirect

/-!
In the pending case the async continuation subscribes before settlement.
With an already settled target the resume job is queued immediately,
before adoption. Check the referenced promise in the actual task table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndirectLaunch
open Test262 Test262.DynamicIndirect
open Flow (Runs)
open Flow.Linear (Code machine effect fetch)
open HandledThen (tick tick_eq)
variable {time : Timing} {s t : Engine} {id : Nat}

def boot : Timing → Code Engine Unit
  | .innerFirst => tick (fun s => s.settle 1 inner) <| tick (fun s => s.settle 0 outer) (.done ())
  | .outerFirst => tick (fun s => s.settle 0 outer) <| tick (fun s => s.settle 1 inner) (.done ())
  | .beforeAdoption | .afterAdoption => tick (fun s => s.settle 0 outer) (.done ())

def setup (time : Timing) : Code Engine Unit :=
  tick (fun s => s.alloc.alloc.alloc.subscribe 0 .invoke) <|
    tick (fun s => s.alloc.subscribe 2 .done) (boot time)

theorem setup_eq : effect (setup time) {} = (startJobs time).map (Prod.mk ()) := by
  cases time <;> rfl

def subscribe (id : Nat) : Code Engine Unit :=
  (NativePromise.check id true).bind fun
  | 3 => .read fun e => fetch (DynamicNativePromise.resolve e id) fun reused =>
      fetch (e.alloc.subscribe reused .resume) fun t =>
        .write {t with queue := t.queue ++ [(.adopt,.fulfilled (.promise 4))]} (.done ())
  | _ => .blocked "missing identity probe"

theorem subscribe_eq :
    effect (subscribe id) s = (do
      let 3 ← DynamicNativePromise.inspect s id true | none
      let reused ← DynamicNativePromise.resolve s id
      let t ← s.alloc.subscribe reused .resume
      pure ((),{t with queue := t.queue ++ [(.adopt,.fulfilled (.promise 4))]})) := by
  rw [subscribe,Flow.Linear.sequence,NativePromise.check_eq]
  cases h : s.lookup id with
  | none =>
    rw [DynamicNativePromise.inspect,DynamicNativePromise.absent h]
    rfl
  | some =>
    have known := DynamicNativePromise.available h
    rw [known.checked,known.reuses]
    change effect (fetch (DynamicNativePromise.resolve s id) _) s = _
    rw [known.reuses]
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
    cases s.alloc.subscribe id .resume <;> rfl

def dispatch (id : Nat) : Code Engine Unit :=
  .read fun e =>
    match e.queue with
    | [(.invoke,.fulfilled (.object 0))] => .write {e with queue := []} (subscribe id)
    | _ => .blocked "expected first namespace"

theorem dispatch_eq : effect (dispatch id) s = (launch s id).map (Prod.mk ()) := by
  rw [dispatch,effect,launch]
  cases s.queue with
  | nil => rfl
  | cons item rest =>
    obtain ⟨handler,result⟩ := item
    cases handler with
    | invoke =>
      cases result with
      | rejected => rfl
      | fulfilled v =>
        cases v with
        | object i =>
          cases i with
          | succ => rfl
          | zero =>
            cases rest with
            | cons => rfl
            | nil =>
              change effect (subscribe id) {s with queue := []} = _
              dsimp only
              rw [subscribe_eq]
              generalize ({s with queue := []} : Engine) = u
              cases h : u.lookup id with
              | none => rw [DynamicNativePromise.inspect,DynamicNativePromise.absent h]; rfl
              | some =>
                have known := DynamicNativePromise.available h
                rw [known.checked,known.reuses]
                dsimp only [Option.bind_eq_bind,Option.bind_some]
                cases u.alloc.subscribe id .resume <;> rfl
        | _ => rfl
    | _ => rfl

theorem dispatch_iff : Runs machine (dispatch id) s () t ↔ launch s id = some t := by
  rw [Flow.Linear.runs_iff,dispatch_eq]
  cases launch s id with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

end JsProof.JSCert.Registered.IndirectLaunch

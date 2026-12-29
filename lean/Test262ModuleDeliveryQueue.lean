import Test262AsyncPromise
import Test262Reflexivity

/-!
Promise projection for ContinueDynamicImport. The prototype starts with
a writable then data property. Public chaining performs a property call.
The saved intrinsic and PerformPromiseThen both subscribe directly.
The installed wrapper increments its counter and forwards the same
receiver and arguments. Only fulfilled, native promises are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace JsProof.Test262.ModuleDelivery.Queue

inductive Method where
  | internal | saved | property
  deriving Repr, DecidableEq

inductive Job where
  | link | element (index : Nat) | resolve | compare | done
  deriving Repr, DecidableEq

structure State where
  promises : Async.State Job
  installed : Bool
  calls : Nat := 0
  deriving Repr

def intercept (s : State) : Method → State
  | .property => if s.installed then {s with calls := s.calls + 1} else s
  | _ => s

def subscribe (s : State) (via : Method) (id : Nat) (job : Job) : Option State := do
  let t := intercept s via
  return {t with promises := ← t.promises.subscribe id job}

theorem direct (s : State) (id j) : subscribe s .internal id j = subscribe s .saved id j := rfl

theorem counted {s : State} (installed : s.installed = true) :
    (intercept s .property).calls = s.calls + 1 := by
  rw [intercept,installed]
  rfl

-- SafePerformPromiseAll connects the resolve-element functions to
-- native capabilities without a property lookup, for any list size.
def attach (s : State) (index : Nat) : List Nat → Option State
  | [] => some s
  | id::xs => do attach (← subscribe s .internal id (.element index)) (index+1) xs

theorem unchanged {s t index ids} (ok : attach s index ids = some t) :
    t.calls = s.calls ∧ t.installed = s.installed := by
  induction ids generalizing s index with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons id xs ih =>
    rw [attach] at ok
    cases h : s.promises.subscribe id (.element index) with
    | none =>
      have miss : subscribe s .internal id (.element index) = none := by
        unfold subscribe
        change (s.promises.subscribe id (.element index) >>= _) = _
        rw [h]
        rfl
      rw [miss] at ok
      contradiction
    | some q =>
      have hit : subscribe s .internal id (.element index) = some {s with promises := q} := by
        unfold subscribe
        change (s.promises.subscribe id (.element index) >>= _) = _
        rw [h]
        rfl
      rw [hit] at ok
      exact ih (s := {s with promises := q}) (index := index+1) ok

def settle (s : State) (id : Nat) (v : Async.Value := .scalar .undef) : Option State := do
  return {s with promises := ← s.promises.settle id (.fulfilled v)}

def next (s : State) (j : Job) (v : Async.Value := .scalar .undef) : Option State := do
  let (k,r)::rest := s.promises.queue | none
  guard (j == k && r == .fulfilled v)
  return {s with promises := {s.promises with queue := rest}}

def joined (s : State) (hasDependency : Bool) : Option State := do
  if !hasDependency then return s
  let t ← attach s 0 [3]
  let t ← subscribe t .internal 4 .resolve
  let t ← next (← settle t 3) (.element 0)
  next (← settle t 4 (.object 1)) .resolve (.object 1)

-- 0 is the outer request, 1 its handler result and 2 the load promise.
-- 3 and 4 are used only on the single awaited dependency path. The job
-- consuming namespace 0 restores the intrinsic before the comparisons.
def protocol (watched hasDependency : Bool) (via : Method) : Option (Nat × Bool) := do
  let q := ({} : Async.State Job).alloc.alloc.alloc.alloc.alloc
  let s ← subscribe ⟨q,watched,0⟩ via 0 .compare
  let s ← subscribe s via 1 .done
  let s ← subscribe s .internal 2 .link
  let s ← next (← settle s 2) .link
  let s ← joined s hasDependency
  let s ← next (← settle s 0 (.object 0)) .compare (.object 0)
  let s := {s with installed := false}
  let s ← next (← settle s 1) .done
  guard (s.promises.queue.isEmpty && s.promises.unhandled.isEmpty)
  return (s.calls,s.installed)

def run (watched hasDependency : Bool) :=
  protocol watched hasDependency (if watched then .saved else .property)

theorem quiet (watched hasDependency) : run watched hasDependency = some (0,false) := by
  cases watched <;> cases hasDependency <;> kernel_rfl

theorem distinguishes (hasDependency) : protocol true hasDependency .property = some (2,false) := by
  cases hasDependency <;> kernel_rfl

end JsProof.Test262.ModuleDelivery.Queue

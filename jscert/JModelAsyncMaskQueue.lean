import JModelAsyncMaskBody

/-!
The async body completes its own promise before the Script subscribes.
Subscription queues a check and records the completion continuation as
pending. Each job consumes a different queue head.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Masked
open Test262 Flow.Linear
open AsyncWithMask (World Event fulfilled undef react)

def openQueue (g : Bool) : Code World Unit :=
  (AsyncMachine.modify fun s : World => s.alloc.settle 0 (fulfilled g)).bind fun _ =>
  (AsyncMachine.modify fun s : World => s.alloc.subscribe 0 .checkCalls).bind fun _ =>
  AsyncMachine.modify fun s : World => s.alloc.subscribe 1 .finish

def opened (g : Bool) : World :=
  let v := ({} : World).alloc.notify 0 [] (fulfilled g)
  let u := {v.alloc with queue := [(.checkCalls,fulfilled g)]}
  u.alloc.put 1 (.pending [.finish])

def resumed (g : Bool) : World :=
  ({opened g with queue := []} : World).notify 1 [.finish] (.fulfilled undef)

def finished (g : Bool) : World :=
  ({resumed g with queue := []} : World).notify 2 [] (.fulfilled undef)

def nextJob (g : Bool) (c : Nat) : Code World Event :=
  Flow.Plan.action (fun q => (react g c q).map Prod.swap) "unexpected callback"

theorem queued (g : Bool) :
    AsyncMachine.Ends (openQueue g) {} () (opened g) ∧
    AsyncWithMask.subscribe g = some (opened g) ∧
    (opened g).queue = [(.checkCalls,fulfilled g)] ∧
    (opened g).lookup 1 = some (.pending [.finish]) := by
  cases g <;> exact ⟨trace_iff.mpr rfl,rfl,rfl,rfl⟩

theorem posted (g : Bool) (c : Nat) :
    AsyncMachine.Ends (nextJob g c) (opened g) (.checkedCalls c) (resumed g) ∧
    (resumed g).queue = [(.finish,.fulfilled undef)] ∧
    AsyncMachine.Ends (nextJob g c) (resumed g) .done (finished g) ∧
    (finished g).queue = [] ∧ (finished g).unhandled = [] ∧
    (finished g).lookup 2 = some (.settled (.fulfilled undef)) ∧
    AsyncWithMask.drain g c (opened g) = some [.checkedCalls c,.done] := by
  cases g <;> exact ⟨trace_iff.mpr rfl,rfl,trace_iff.mpr rfl,rfl,rfl,rfl,rfl⟩

theorem next_iff {g : Bool} {c : Nat} {s t : World} {e : Event} :
    AsyncMachine.Ends (nextJob g c) s e t ↔ react g c s = some (t,e) := by
  rw [nextJob,AsyncMachine.action_iff]
  rcases react g c s with _ | ⟨x,y⟩ <;> constructor <;> intro h <;> cases h <;> rfl

end JsProof.JSCert.Registered.Masked

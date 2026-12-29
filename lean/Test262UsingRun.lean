import Test262UsingRunCall

/-!
A homogeneous list of non-null lexical resources. Each disposal consumes exactly one registration, even after an exception. Include the heap returned by a throwing call before combining it with a pending abrupt completion. Promise settlement is followed by the next lexical operation; there is no synthetic stack-dispose promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingRun
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

def dispose (env : Env) (k : Family) :
    List Ticket → Saved → World → Option (Saved × World)
  | [],c,h => some (c,h)
  | x::xs,c,h => do
    let response ← invoke env k x h
    let (result,t) := Resources.combine 39 c (response.result,response.heap)
    dispose env k xs result t

inductive Disposed (env : Env) (k : Family) :
    List Ticket → Saved → World → List Invocation → Saved × World → Prop where
  | empty : Disposed env k [] c h [] (c,h)
  | more : Called env k item h r →
      Resources.combine 39 c (r.result,r.heap) = (d,t) →
      Disposed env k xs d t events out →
      Disposed env k (item::xs) c h (item.call::events) out

theorem disposed {env k xs c h out} (ok : dispose env k xs c h = some out) :
    Disposed env k xs c h (xs.map Ticket.call) out := by
  induction xs generalizing c h with
  | nil => cases ok; exact .empty
  | cons x xs ih =>
    obtain ⟨r,go,left⟩ := unpack ok
    exact .more (called go) (Prod.ext rfl rfl) (ih left)

theorem Disposed.once {env k xs c h events out} (ok : Disposed env k xs c h events out) :
    events = xs.map Ticket.call ∧ events.length = xs.length := by
  induction ok with
  | empty => exact ⟨rfl,rfl⟩
  | more _ _ _ ih => exact ⟨congrArg (List.cons _) ih.1,congrArg Nat.succ ih.2⟩

theorem Disposed.synchronous {env k xs c h events out} (ok : Disposed env k xs c h events out)
    (kind : k = .sync) :
    Resources.Drained 39 (ResourceEffect.sync env) (xs.map Ticket.entry) c h out := by
  induction ok with
  | empty => exact .nil
  | @more item h reply c d t tail _ _ first combined _ ih =>
    cases first with
    | thrown isAsync | deferred isAsync => cases kind.symm.trans isAsync
    | @synchronous r u _ dispatch call =>
      cases r with
      | ok v =>
        cases combined
        exact .normal dispatch call ih
      | error e =>
        cases c with
        | ok v => cases combined; exact .first dispatch call ih
        | error prev => exact .additional dispatch call (Prod.ext rfl rfl) (by
            cases combined; exact ih)

inductive Resumed (env : Env) :
    Resources.Cursor → World → List Invocation → Saved × World → Prop where
  | done : Resources.next state = .done c → Resumed env state h [] (c,h)
  | next : Resources.next state = .call item.call item.wrapped rest →
      Called env .async item h reply →
      Resources.continueWith 39 rest reply.result reply.waited reply.heap = (nextState,t) →
      Resumed env nextState t events out →
      Resumed env state h (item.call::events) out

theorem Disposed.asynchronous {env k xs c h events out} (ok : Disposed env k xs c h events out)
    (kind : k = .async) (waited : Bool) :
    Resumed env ⟨xs.map Ticket.entry,c,false,waited⟩ h events out := by
  cases kind
  induction ok generalizing waited with
  | empty => exact .done rfl
  | @more item h reply c d t tail _ _ first combined _ ih =>
    refine .next (item.async_head tail c waited) first ?_ (ih (reply.waited || waited))
    unfold Resources.continueWith
    dsimp only
    rw [combined]

def leave (ops : Hooks) (f : Frame) (k : Family) (names : List String)
    (prior : Saved) : Option (Saved × World) := do
  let (stack,t) ← register f.env ops k names [] f.heap
  dispose f.env k stack prior t

structure Exited (ops : Hooks) (f : Frame) (k : Family) (names : List String)
    (prior : Saved) (out : Saved × World) : Prop where
  order : ∃ tickets t, Initialized f.env ops k names f.heap tickets t ∧
    tickets.length = names.length ∧
    Disposed f.env k tickets.reverse prior t (tickets.reverse.map Ticket.call) out

theorem exited {ops f k names prior out} (ok : leave ops f k names prior = some out) :
    Exited ops f k names prior out := by
  obtain ⟨⟨stack,t⟩,init,go⟩ := unpack ok
  obtain ⟨xs,ordered,saved⟩ := registered init
  rw [List.append_nil] at saved
  subst stack
  exact ⟨xs,t,ordered,ordered.length,disposed go⟩

end JsProof.Test262.UsingRun

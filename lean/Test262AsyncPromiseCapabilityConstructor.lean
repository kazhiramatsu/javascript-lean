import Test262AsyncPromiseCapabilityFlow

/-!
Custom constructors supply both functions in one executor call. A saved or external return object does not allocate a native result slot. The native promise arguments of resolveAs all have the intrinsic constructor in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open Async (Outcome)
open PromiseMethod (Pair)

def native (cap : Pair) : Capability :=
  ⟨.promise cap.dest,.native cap false,.native cap true⟩

def supplied (cap : Pair) (reason : Reason) (replace : Bool) : Capability :=
  ⟨.promise cap.dest,.raising cap.dest reason,.rejecting cap replace⟩

def construct : Builder → Flow Capability
  | .intrinsic => do return native (← allocate)
  | .custom reason replace => do
    record (.create (← snapshot).world.tasks.fresh)
    let cap ← allocate
    record (.enter cap.dest)
    return supplied cap reason replace
  | .returning saved => do
    record (.explicit (.promise saved.dest))
    return native saved
  | .subclass v => do
    if (← snapshot).bad then
      record (.explicit v)
      return ⟨v,.external false,.external true⟩
    return native (← allocate)

inductive Completion (α : Type) where
  | normal (x : α)
  | abrupt (e : Async.Value)
  deriving Repr

def Reason.value : Reason → Flow Async.Value
  | .saved e => pure e
  | .fresh => AsyncPromiseCapability.fresh true

def Resolver.invoke (arg : Async.Value) : Resolver → Flow (Completion Unit)
  | .native cap reject => do
    attempt cap (Async.outcome reject arg)
    return .normal ()
  | .raising id reason => do
    let e ← reason.value
    record (.throws id arg e)
    return .abrupt e
  | .rejecting cap replace => do
    let v ← if replace then fresh true else pure arg
    record (.reject cap.dest arg v)
    attempt cap (.rejected v)
    return .normal ()
  | .external _ => unavailable

def resolveAs (builder : Builder) (v : Async.Value) : Flow (Completion Async.Value) := do
  if let .intrinsic := builder then
    if let .promise id := v then
      record (.cast id)
      return .normal v
  let c ← construct builder
  match ← c.resolve.invoke v with
  | .normal () => return .normal c.result
  | .abrupt e => return .abrupt e

theorem supplied_pair (s : State) (reason : Reason) (replace : Bool) :
    let cap := s.world.fresh
    let actions := s.actions ++ [.create cap.dest,.enter cap.dest]
    (construct (.custom reason replace)).erase s =
      some (supplied cap reason replace,{s with world := s.world.allocate,actions}) := by
  dsimp only
  change some (supplied s.world.fresh reason replace,
    {s with world := s.world.allocate, actions := (s.actions ++ [Action.create s.world.tasks.fresh]) ++
      [Action.enter s.world.tasks.fresh]}) = _
  rw [List.append_assoc]
  rfl

theorem saved_pair (s : State) (cap : Pair) :
    (construct (.returning cap)).erase s = some (native cap,
      {s with actions := s.actions ++ [.explicit (.promise cap.dest)]}) := rfl

theorem reuse_native (s : State) (id : Nat) :
    (resolveAs .intrinsic (.promise id)).erase s =
      some (.normal (.promise id),{s with actions := s.actions ++ [.cast id]}) := rfl

theorem raising (s : State) (cap : Pair) (e v : Async.Value) (replace : Bool) :
    ((supplied cap (.saved e) replace).resolve.invoke v).erase s =
      some (.abrupt e,{s with actions := s.actions ++ [.throws cap.dest v e]}) := rfl

theorem external_pair (s : State) (v : Async.Value) (bad : s.bad = true) :
    (construct (.subclass v)).erase s =
      some (⟨v,.external false,.external true⟩,{s with actions := s.actions ++ [.explicit v]}) := by
  obtain ⟨world,actions,over,flag⟩ := s
  change flag = true at bad
  subst flag
  rfl

end JsProof.Test262.AsyncPromiseCapability

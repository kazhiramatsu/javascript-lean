import Test262AsyncPromiseCapabilitySyntax

/-!
Every supported script transition carries native heap and history evidence. Abrupt JavaScript completion is explicit data and can still carry effects. Outer none denotes unsupported evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (World Pair Segment)
open Async (Outcome)

structure Move (s : State) (α : Type) where
  result : α
  final : State
  effects : Segment s.world final.world
  actions : ∃ added, final.actions = s.actions ++ added

structure Flow (α : Type) where
  run : (s : State) → Option (Move s α)

variable {α β : Type}

def Flow.pure (a : α) : Flow α :=
  ⟨fun s => some ⟨a,s,.refl _,[],(List.append_nil _).symm⟩⟩

def Flow.bind (x : Flow α) (k : α → Flow β) : Flow β := ⟨fun s => do
  let r ← x.run s
  let t ← (k r.result).run r.final
  return ⟨t.result,t.final,r.effects.trans t.effects,by
    obtain ⟨first,seen⟩ := r.actions
    obtain ⟨rest,more⟩ := t.actions
    exact ⟨first ++ rest,by rw [more,seen,List.append_assoc]⟩⟩⟩

instance flowMonad : Monad Flow where
  pure := Flow.pure
  bind := Flow.bind

def unavailable : Flow α := ⟨fun _ => none⟩

def snapshot : Flow State :=
  ⟨fun s => some ⟨s,s,.refl _,[],(List.append_nil _).symm⟩⟩

def record (e : Action) : Flow Unit :=
  ⟨fun s => some ⟨(),{s with actions := s.actions ++ [e]},.refl _,[e],rfl⟩⟩

def setOverride (enabled : Bool) : Flow Unit :=
  ⟨fun s => some ⟨(),{s with override := enabled,actions := s.actions ++ [.override enabled]},
    .refl _,[.override enabled],rfl⟩⟩

def setDerived (bad : Bool) : Flow Unit :=
  ⟨fun s => some ⟨(),{s with bad,actions := s.actions ++ [.derived bad]},
    .refl _,[.derived bad],rfl⟩⟩

def nativeStep (op : World → Option World)
    (localStep : ∀ {s t}, op s = some t → Segment s t) : Flow Unit := ⟨fun s =>
  match h : op s.world with
  | none => none
  | some w => some ⟨(),{s with world := w},localStep h,[],(List.append_nil _).symm⟩⟩

def update (op : World → World) (proof : ∀ w, Segment w (op w)) : Flow Unit :=
  ⟨fun s => some ⟨(),{s with world := op s.world},proof _,[],(List.append_nil _).symm⟩⟩

def allocate : Flow Pair := do
  let cap := (← snapshot).world.fresh
  update World.allocate Segment.allocate
  return cap

def reserve (name : String) (v : Async.Value) : Flow Unit :=
  update (fun w => w.bind name (.value v)) (fun _ => .refl _)

def method (v : Async.Value) (code : List PromiseMethod.Call) : Flow Unit :=
  update (fun w => PromiseMethod.install w v (.callable (.custom code))) (fun _ => .refl _)

def attempt (cap : Pair) (r : Outcome) : Flow Unit :=
  nativeStep (fun w => w.attempt cap r) Segment.attempt

def verify (op : PromiseMethod.Test) : Flow Unit :=
  nativeStep (fun w => w.verify op) Segment.verify

def fresh (error : Bool) : Flow Async.Value := do
  let n := (← snapshot).world.nextObject
  update (fun w => {w with nextObject := w.nextObject+1}) Segment.object
  return if error then .testError n else .object n

def exposed (target : Async.Value) (cap : Pair) : Flow Unit := do
  let w := (← snapshot).world
  let .callable (.custom code) := w.getThen target | unavailable
  nativeStep (fun t => PromiseMethod.calls cap (some target) t code) Segment.calls

def Flow.erase (p : Flow α) (s : State) : Option (α × State) := do
  let r ← p.run s
  return (r.result,r.final)

theorem Flow.return_then (p : Flow α) (s : State) :
    ((pure () : Flow Unit) >>= fun _ => p).erase s = p.erase s := by
  change (Flow.bind (Flow.pure ()) (fun _ => p)).erase s = p.erase s
  change ((p.run s >>= fun t => some t) >>= fun t => some (t.result,t.final)) =
    (p.run s >>= fun t => some (t.result,t.final))
  cases p.run s <;> rfl

theorem Flow.preserved {p : Flow α} {s t : State} {a : α} (ok : p.erase s = some (a,t)) :
    Segment s.world t.world ∧ ∃ added, t.actions = s.actions ++ added := by
  unfold erase at ok
  obtain ⟨r,_,ok⟩ := Async.bind_some ok
  cases ok
  exact ⟨r.effects,r.actions⟩

end JsProof.Test262.AsyncPromiseCapability

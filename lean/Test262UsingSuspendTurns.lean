import Test262UsingSuspendQueue

/-!
The worker awaits the first trigger before f returns its promise. The outer code releases it, subscribes to its own latch, then returns to asyncTest. The worker awakes, resolves the outer latch and reaches the second suspension on the same stack. The second outer snapshot precedes activation of the worker's final segment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceEffect (assign)
open UsingRun (Ticket)
open JsProof.Objects.Generator.Scope (Boundary)

def latch (r : Resolver) (f : Frame) := wait r.names.promise r.slot r.names.task f
def Latched (r : Resolver) (f t : Frame) := Waiting r.names.promise r.slot r.names.task f t

def snapshot (name : String) (f : Frame) : Option Frame := do
  let v ← ResourceEffect.source f.env f.heap disposed
  assign f name v

def Recorded (name : String) (f t : Frame) :=
  ∃ v, ResourceEffect.source f.env f.heap disposed = some v ∧ assign f name v = some t

def launch (r : Actors) (f : Frame) : Option Frame := do
  let t ← latch r.f1 f
  let u ← assign t result (.object r.handle)
  let v ← snapshot beforeA u
  let w ← invoke r.f1 v
  let z ← latch r.body w
  guard ((jobs z).fresh = 5)
  -- The final asyncTest .then creates one further otherwise unused promise.
  let (_,h) := ResourcePromise.fresh 11 z.heap
  subscribe 0 5 {z with heap:=h}

def Launched (r : Actors) (f out : Frame) : Prop :=
  ∃ t u v w z, Latched r.f1 f t ∧ assign t result (.object r.handle) = some u ∧
    Recorded beforeA u v ∧ Invoked r.f1 v w ∧ Latched r.body w z ∧ (jobs z).fresh = 5 ∧
    Subscribed 0 5 {z with heap:=(ResourcePromise.fresh 11 z.heap).2} out

theorem launched {r f out} (ok : launch r f = some out) : Launched r f out := by
  obtain ⟨t,one,rest⟩ := unpack ok
  obtain ⟨u,two,rest⟩ := unpack rest
  obtain ⟨v,snap,rest⟩ := unpack rest
  obtain ⟨w,call,rest⟩ := unpack rest
  obtain ⟨z,more,rest⟩ := unpack rest
  obtain ⟨_,fresh,last⟩ := unpack rest
  exact ⟨t,u,v,w,z,waiting one,two,unpack snap,invoked call,waiting more,gate.mp fresh,subscribed last⟩

def worker (r : Actors) (f : Frame) : Option Frame := do
  let t ← pop 1 f
  let u ← invoke r.body t
  latch r.f2 u

def Worker (r : Actors) (f out : Frame) : Prop :=
  ∃ t u, Head 1 f t ∧ Invoked r.body t u ∧ Latched r.f2 u out

theorem woke {r f out} (ok : worker r f = some out) : Worker r f out := by
  obtain ⟨t,first,rest⟩ := unpack ok
  obtain ⟨u,call,rest⟩ := unpack rest
  exact ⟨t,u,head first,invoked call,waiting rest⟩

def caller (r : Actors) (f : Frame) : Option Frame := do
  let t ← pop 2 f
  let u ← snapshot beforeB t
  let v ← invoke r.f2 u
  wait result r.output 4 v

def Caller (r : Actors) (f out : Frame) : Prop :=
  ∃ t u v, Head 2 f t ∧ Recorded beforeB t u ∧ Invoked r.f2 u v ∧
    Waiting result r.output 4 v out

theorem called {r f out} (ok : caller r f = some out) : Caller r f out := by
  obtain ⟨t,first,rest⟩ := unpack ok
  obtain ⟨u,snap,rest⟩ := unpack rest
  obtain ⟨v,call,last⟩ := unpack rest
  exact ⟨t,u,v,head first,unpack snap,invoked call,waiting last⟩

def saved (p : Program) (r : Actors) : Generator.Scope.Saved := ⟨p.kind,r.item.entry⟩

def Preserved (p : Program) (r : Actors) : Prop :=
  let token := some (saved p r)
  Generator.Scope.trace token [.suspendAwait,.suspendAwait] = some ([],token) ∧
  ∀ tail, Generator.Scope.trace token (.suspendAwait::.suspendAwait::.leave::tail) =
    some ([r.item.call],none)

theorem preserved {p f r z} (ok : Acquired p f r z) : Preserved p r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,got,_,_,_⟩ := ok
  have target : (saved p r).target = some r.item.call := by
    unfold saved
    generalize r.item = item at got ⊢
    cases got with
    | direct _ => exact Generator.Scope.direct _ _ _
    | adapted eq _ _ =>
      rw [eq]
      exact Generator.Scope.wrapped _ _
  have live : Boundary.leave ∉ [Boundary.suspendAwait,.suspendAwait] := by
    intro h
    cases h with
    | tail _ h => cases h with | tail _ h => cases h
  exact ⟨Generator.Scope.retained _ live _,fun tail =>
    Generator.Scope.once target _ tail live⟩

end JsProof.Test262.UsingSuspend

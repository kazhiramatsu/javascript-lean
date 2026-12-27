import Test262AsyncPromiseInputsObserve

/-!
All initializer and pre-registration resolver calls execute first. Registration precedes post-registration resolver calls. An independent pulse drives the host when an empty race must stay pending.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (scriptRun)
open AsyncPromiseOrder (State)

def root (f : File) : State := {world := { helpers := f.helper }}

def prefixRun (f : File) : Option (Origin × State) := do
  let w ← scriptRun (root f).world f.setup
  let (o,s) ← acquire ((root f).replace w) f.op f.source
  let t ← AsyncPromiseOrder.store s (.promise o.cap.dest) f.save
  return (o,t)

-- An absent link pair is a forwarding reaction. It has a real child
-- promise even though no JavaScript handler is present.
def pulse (s : State) : Option State := do
  let (id,w) ← PromiseMethod.start s.world (.immediate false PromiseMethod.undefined)
  let (_,t) ← AsyncPromiseOrder.chain (s.replace w) (.promise id) [marker,marker,hostLink]
  return t

def finishSetup (s : State) : Client → Option State
  | .pending => pulse s
  | .inspect .. => some s

def postLink (s : State) (c : Context) (direct : Bool) : Option State :=
  if direct then some s else s.listen c.watcher.dest (.client hostLink)

def attach (o : Origin) (s : State) (client : Client) : Option Snapshot := do
  let t ← s.listen o.cap.dest (.client marker)
  let c := Context.mk o s.world.fresh t.world.fresh
  let u ← postLink t c client.direct
  let v ← finishSetup u client
  return ⟨c,v⟩

def File.launch (f : File) : Option Snapshot := do
  let (o,s) ← prefixRun f
  let snap ← attach o s f.client
  let w ← scriptRun snap.state.world f.later
  return { snap with state := snap.state.replace w }

theorem launch_iff {f : File} {first : Snapshot} :
    f.launch = some first ↔ ∃ o s snap w,
      prefixRun f = some (o,s) ∧ attach o s f.client = some snap ∧
      scriptRun snap.state.world f.later = some w ∧
      first = ⟨snap.context,snap.state.replace w⟩ := by
  unfold File.launch
  constructor
  · intro h
    obtain ⟨⟨o,s⟩,a,h⟩ := Async.bind_some h
    obtain ⟨snap,b,h⟩ := Async.bind_some h
    obtain ⟨w,c,h⟩ := Async.bind_some h
    cases h
    exact ⟨o,s,snap,w,a,b,c,rfl⟩
  · rintro ⟨o,s,snap,w,a,b,c,rfl⟩
    rw [a]
    change (attach o s f.client >>= _) = _
    rw [b]
    change (scriptRun snap.state.world f.later >>= _) = _
    rw [c]
    rfl

end JsProof.Test262.AsyncPromiseInputs

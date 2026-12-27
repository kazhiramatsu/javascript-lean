import Test262AsyncPromiseCapabilitySelf

/-!
A custom then first captures a new thenable, not its eventual value. In the derived constructor variant the result of then is the caller's object. A reaction tag identifies the source, and no fictitious promise is allocated for the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (Pair World Tag Segment Job)

def methodCode : List PromiseMethod.Call := [.invoke false (.read "value")]

def customRace : Flow Pair := do
  let value ← fresh false
  reserve "value" value
  let bridge ← fresh false
  reserve "thenableValue" bridge
  method bridge methodCode
  let input ← allocate
  attempt input Async.unitResult
  method (.promise input.dest) [.invoke false (.read "thenableValue")]
  let output ← allocate
  let receiver ← staticResolve (.promise input.dest)
  exposed receiver output
  return output

def deferred := PromiseMethod.deferredJob 1 (.object 1) (.custom methodCode)

theorem transfer :
    ∃ s, customRace.erase {} = some (⟨1,1⟩,s) ∧
      s.actions = [.cast 0] ∧ s.world.tasks.fresh = 2 ∧
      s.world.tasks.lookup 0 = some (.settled Async.unitResult) ∧
      s.world.tasks.lookup 1 = some (.pending []) ∧ s.world.claimed = [1,0] ∧
      s.world.tasks.queue = [deferred] ∧
      (∀ later, s.world.attempt ⟨1,1⟩ later = some s.world) ∧
      ∃ t, PromiseMethod.engine.step s.world = some t ∧
        t.tasks.lookup 1 = some (.settled (.fulfilled (.object 0))) ∧
        t.tasks.queue = [] ∧ t.claimed = [2,1,0] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ => rfl),_,rfl,rfl,rfl,rfl⟩

def passTag (p : Pair) : Tag := .reaction p (.thenPair .absent .absent)

def subscribe (cap : Pair) (w : World) : Option World := do
  let tasks ← w.tasks.subscribe cap.dest (passTag cap)
  return {w with tasks}

theorem subscribe_local {cap : Pair} {s t : World} (h : subscribe cap s = some t) :
    Segment s t := by
  unfold subscribe at h
  obtain ⟨_,ok,h⟩ := Async.bind_some h
  cases h
  exact ⟨.refl _,.subscribe ok⟩

def externalThen (input : Pair) (cap : Capability) : Flow Async.Value := do
  let .external false := cap.resolve | unavailable
  let .external true := cap.reject | unavailable
  nativeStep (subscribe input) subscribe_local
  record (.observe input.dest cap.result)
  return cap.result

def derived : Flow Target := do
  let obj ← fresh false
  reserve "object" obj
  let source := (← snapshot).world.fresh
  let .normal _ ← resolveAs (.subclass obj) obj | unavailable
  setDerived true
  let child ← construct (.subclass obj)
  let v ← externalThen source child
  reserve "q" v
  setDerived false
  verify (.same (.read "q") (.read "object"))
  return ⟨source,v⟩

theorem no_result_slot :
    ∃ s, derived.erase {} = some (⟨⟨0,0⟩,.object 0⟩,s) ∧
      s.bad = false ∧ s.world.tasks.fresh = 1 ∧
      s.world.tasks.lookup 0 = some (.settled (.fulfilled (.object 0))) ∧
      s.world.tasks.queue = [(passTag ⟨0,0⟩,.fulfilled (.object 0))] ∧
      s.world.host.trace = [.check true] ∧
      s.actions = [.derived true,.explicit (.object 0),.observe 0 (.object 0),.derived false] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseCapability

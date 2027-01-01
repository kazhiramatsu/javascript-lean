import FlowEffects
import FlowMethodFacts
import JOrdinary

/-!
Use the same identities, descriptor flags and actual Heap Flow.Slots on both
sides. A write in the function machine feeds the independent Test262
ordinary-object rules and then the positive JSCert ordinary-get rules.
A concrete search is usable only if no internal method interposes on
that key before reaching its descriptor.
-/
namespace JsProof.JSCert.FlowBridge
open JsProof.Flow
open Objects (Object Descriptor Search)
set_option Elab.async false
set_option backward.match.sparseCases false

variable {m : Module} {i j : Nat} {o : Object} {k : Flow.Key} {x v : Val}
  {w e c : Bool} {sys : Machine} {s t : World}

theorem data_get (ordinary : Module.callableIn m s.heap i = none)
    (clear : Flow.Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length (some ⟨j,.data v w e c⟩)) :
    Runs sys (Act.readAt m i k) s (.ok v) s ∧
    (∀ call, Objects.Get call s.heap i k (.object i) s.heap.nodes.length (.normal v,s.heap)) ∧
    Ordinary.JSGet s.heap i k (.normal v,s.heap) := by
  have get : ∀ call, Objects.Get call s.heap i k (.object i) s.heap.nodes.length
      (.normal v,s.heap) := fun _ => ⟨_,path,.data⟩
  refine ⟨.readFound ordinary clear path .done,get,?_⟩
  apply Ordinary.liftGet (get fun _ _ _ h => (.typeError,h))
  intro other search
  cases search.deterministic path
  trivial

theorem accessor_get {g : Nat} {setter : Option Nat} {call : Objects.Calls Flow.Slots}
    {out : Reply} {ans : Objects.Outcome Flow.Slots Val}
    (ordinary : Module.callableIn m s.heap i = none)
    (clear : Flow.Proxy.barrier s.heap i k = none)
    (path : Search s.heap i k s.heap.nodes.length
      (some ⟨j,.accessor (some g) setter e c⟩))
    (ran : Runs sys (.send (.invoke g (.object i) [])) s out t)
    (same : call g (.object i) [] s.heap = ans)
    (reply : (match ans.1 with
      | .normal v => Except.ok v
      | .throwValue v => .error (.throwValue v)
      | .typeError => .error .typeError) = out)
    (store : ans.2 = t.heap)
    (called : Ordinary.CallsOK call s.heap (.object i) (some (.accessor (some g) setter e c))) :
    Runs sys (Act.readAt m i k) s out t ∧
    Ordinary.JSGet s.heap i k ans ∧
    ans.2 = t.heap ∧
    (∀ x, ans.1 = .throwValue x → out = .error (.throwValue x)) := by
  refine ⟨.getter ordinary clear path ran,?_,store,?_⟩
  · have get : Objects.Get call s.heap i k (.object i) s.heap.nodes.length ans := by
      rw [← same]
      exact ⟨_,path,.getter⟩
    apply Ordinary.liftGet get
    intro other search
    cases search.deterministic path
    exact called
  · intro x h
    rw [h] at reply
    exact reply.symm

def replaceThenRead (m : Module) (k : Flow.Key) :=
  Act.finishCall (execList m [
    .expr (.assign (.get .self k) (.ident "x")),
    .ret (.get .self k)])

theorem replace_read (hit : Own m s.heap i o k (.data x true e c))
    (recv : Env.current s = some (.ok (.object i))) (arg : Module.lookup m s "x" = some v) :
    let d := Descriptor.data v true e c
    let heap := updateOwn s.heap i o k d
    Runs sys (replaceThenRead m k) s (.ok v) {s with heap := heap} ∧
    (∀ call, Objects.Set call s.heap i k v (.object i) s.heap.nodes.length (.normal true,heap)) ∧
    (∀ call, Objects.Get call heap i k (.object i) heap.nodes.length (.normal v,heap)) ∧
    Ordinary.JSGet heap i k (.normal v,heap) ∧
    (∀ j, j ≠ i → heap.node j = s.heap.node j) ∧
    (∀ q, q ≠ k → (o.put k d).own q = o.own q) := by
  intro d heap
  let u := {s with heap := heap}
  have write : Runs sys (Act.writeAt m i k v) s (.ok v) u := hit.write v
  obtain ⟨read,get,js⟩ :=
    data_get (s := u) (sys := sys) (hit.after d).ordinary (hit.after d).path
      (hit.after d).lookup
  refine ⟨?_,?_,get,js,(hit.frame d).1,(hit.frame d).2.1⟩
  · have prefixStep : Runs sys (exec m (.expr (.assign (.get .self k) (.ident "x"))))
        s (.ok ()) u := by
      have self : Runs sys (eval m .self) s (.ok (.object i)) s := by
        exact Runs.thisResolved m recv
      exact .discard (.assignMember self (.localValue arg) write)
    have finish : Runs sys (Act.finishCall (execList m [.ret (.get .self k)])) u (.ok v) u := by
      have self : Runs sys (eval m .self) u (.ok (.object i)) u := by
        exact Runs.thisResolved m recv
      exact .returned (.member self read)
    have proof : wp sys (replaceThenRead m k)
        (fun out t => out = .ok v ∧ t = u) s :=
      wp.statement prefixStep ⟨_,_,finish,rfl,rfl⟩
    obtain ⟨_,_,run,rfl,rfl⟩ := proof
    exact run
  · intro call
    exact ⟨_,hit.lookup,.data (.replace hit.node hit.field)⟩

end JsProof.JSCert.FlowBridge

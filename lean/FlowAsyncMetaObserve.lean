import FlowAsyncMetaProgram

/-! Eliminate individual VM subplans into the heap graph, ordinary Get,
    and the destructive property-helper trial. These facts also hold for
    the same command plans invoked in a synchronous generator realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Command Event)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMetaComposition (Code driver driver_iff)
open AsyncMeta (Policy Input ObservedLoop)

open GeneratorMetaComposition (generator eval probe)
open GeneratorMeta (Term Seen prototypeObject generatorObject)

variable {s t : World} {i : ObjectId} {k : Key}

theorem allocated {name : String} {info : GeneratorMeta.Code}
    (ran : Runs machine (generator name info) s i t) :
    ∃ p, p ≠ i ∧ s.heap.node p = none ∧ s.heap.node i = none ∧
      t.heap.node p = some prototypeObject ∧
      t.heap.node i = some (generatorObject p name info) ∧
      t.role p = .instanceProto ∧ t.role i = .generator info := by
  rw [Flow.Linear.runs_iff,GeneratorMetaComposition.generator_eq] at ran
  have shape := GeneratorMeta.generated s name info
  rw [Option.some.inj ran] at shape
  exact shape

theorem field_get {hint : String} {e : Term} {r : Seen}
    (ran : Runs machine (eval hint (.field e k)) s r t) :
    ∃ v i, Runs machine (eval "" e) s v t ∧ v.value = .object i ∧ r.receiver = some i ∧
      ∀ call : Objects.Calls Unit,
        Objects.Get call t.heap i k (.object i) 12 (.normal r.value,t.heap) := by
  obtain ⟨v,i,base,obj,receiver,hit⟩ := GeneratorMetaComposition.receiver ran
  exact ⟨v,i,base,obj,receiver,GeneratorMeta.data_get hit⟩

theorem trial {v : Option Datum} {w e c : Bool} {d : Descriptor}
    (ran : Runs machine (probe i k (.descriptor v w e c)) s d t) :
    s.helpers = .property ∧ e = false ∧
    ∃ old ready, d = .data old w false c ∧
      (∀ x, v = some x → old = .primitive x) ∧ AsyncMeta.DataTrial s t i k old w c ready :=
  AsyncMeta.checked (GeneratorMetaComposition.probe_iff.mp ran)

theorem loop_receivers {xs : List Input} {vs : List V}
    (ran : Runs machine (loop (some xs)) s vs t) :
    xs ≠ [] ∧ s.read AsyncMeta.loopBinding = some (.object AsyncMeta.identityMethod) ∧
      vs.length = xs.length ∧ ∀ v : V, AsyncMeta.callSelf (.object AsyncMeta.identityMethod) v = some v := by
  obtain ⟨seen,assigned⟩ := loop_iff.mp ran
  have count := AsyncMeta.inputs_count xs s
  change AsyncMeta.inputs s xs = (vs,t) at assigned
  rw [assigned] at count
  exact ⟨seen.1,seen.2.1,count,seen.2.2.2⟩

end JsProof.Test262.AsyncMetaComposition

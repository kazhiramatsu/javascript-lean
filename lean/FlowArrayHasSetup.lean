import FlowArrayHasSearch

/-! Link the exotic prototype and allocate the coercion pair before
resolving the Array method and Function.prototype.call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}
open Flow.IndexedRead (check check_iff)
open Flow.Runs (bind_iff)
open ArrayHost (methodName methodRef)

def reserve (o : Objects.Object) : Code Memory Unit :=
  .read fun s => .write (s.allocate o).2 (.done ())

def setup : Code Memory Unit :=
  (Flow.ProxyPresence.connect link source proxyId).bind fun _ =>
    (reserve offsetObject).bind fun _ => reserve ArrayHost.freshFn

theorem setup_iff :
    Flow.Runs machine setup p.initial () h ↔ p.setup = some h := by
  rw [setup,bind_iff,ArrayHas.Program.setup]
  constructor
  · rintro ⟨⟨⟩,s,connected,rest⟩
    obtain ⟨⟨⟩,t,object,function⟩ := bind_iff.mp rest
    cases (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp object))
    cases (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp function))
    rw [Flow.ProxyPresence.connect_iff.mp connected]
    rfl
  · intro done
    obtain ⟨s,connected,last⟩ := GeneratorMeta.unpack done
    cases last
    exact ⟨(),s,Flow.ProxyPresence.connect_iff.mpr connected,bind_iff.mpr
      ⟨(),_,.read (.write .done),.read (.write .done)⟩⟩

def resolve (p : ArrayHas.Program) : Code Memory Unit :=
  (check arrayCtor (key "prototype") (.object arrayProto)).bind fun _ =>
    (check arrayProto (key (methodName p.method)) (.object (methodRef p.method))).bind fun _ =>
      check (methodRef p.method) (key "call") (.object ArrayPrepare.callId)

theorem resolved_iff :
    Flow.Runs machine (resolve p) h () t ↔ resolved p h = true ∧ h = t := by
  rw [resolve,bind_iff,resolved,Bool.and_eq_true,Bool.and_eq_true,valid,valid,valid,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟩,_,a,r⟩
    obtain ⟨first,rfl⟩ := check_iff.mp a
    obtain ⟨⟨⟩,_,b,c⟩ := bind_iff.mp r
    obtain ⟨second,rfl⟩ := check_iff.mp b
    obtain ⟨third,rfl⟩ := check_iff.mp c
    exact ⟨⟨⟨first,second⟩,third⟩,rfl⟩
  · rintro ⟨⟨⟨a,b⟩,c⟩,rfl⟩
    exact ⟨(),_,check_iff.mpr ⟨a,rfl⟩,bind_iff.mpr
      ⟨(),_,check_iff.mpr ⟨b,rfl⟩,check_iff.mpr ⟨c,rfl⟩⟩⟩

def Ready (p : ArrayHas.Program) (h : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (setup.bind fun _ => resolve p) p.initial) (Flow.VM.start (.done ()) h)

theorem ready_iff : Ready p h ↔ p.setup = some h ∧ resolved p h = true := by
  rw [Ready,Flow.VM.execution_iff,bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,b⟩
    obtain ⟨ok,rfl⟩ := resolved_iff.mp b
    exact ⟨setup_iff.mp a,ok⟩
  · rintro ⟨a,b⟩
    exact ⟨(),h,setup_iff.mpr a,resolved_iff.mpr ⟨b,rfl⟩⟩

end JsProof.Test262.ArrayHasComposition

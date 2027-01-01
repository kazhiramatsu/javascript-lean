import FlowClassSlotEnter
import FlowClassSlotRefresh

/-! Source-to-VM equivalence for simple function calls, including
    property helper operations. The two modes share the same body program
    with their respective descriptor strictness and live links. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def compile (strict helper : Bool) (p : Program) : Code Focus :=
  (launch strict p).bind fun r => sequenceOf strict helper r p.body

def Invocation (strict helper : Bool) (p : Program) (t : Frame) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile strict helper p) fresh)
    (Flow.VM.start (.done (focus t)) t.heap)

theorem invocation_iff {strict helper p t} :
    Invocation strict helper p t ↔ Executed strict helper p t := by
  rw [Invocation,Flow.VM.execution_iff]
  change Move ((launch strict p).bind _) fresh t ↔ _
  rw [chain]
  constructor
  · rintro ⟨m,start,run⟩
    exact ⟨m,launch_iff.mp start,sequence_iff.mp run⟩
  · rintro ⟨m,start,run⟩
    exact ⟨m,launch_iff.mpr start,sequence_iff.mpr run⟩

theorem strict_empty {helper p t} (run : Invocation true helper p t) :
    t.links = [] :=
  (invocation_iff.mp run).no_strict_aliases

theorem sloppy_map {helper p t} (run : Invocation false helper p t) :
    ∃ m, Move (launch false p) fresh m ∧
      m.links.length = min p.params.length p.args.length ∧
      Traced false helper m p.body t ∧ t.id = m.id ∧
      ∀ l, l ∉ m.links → l ∉ t.links := by
  obtain ⟨m,start,steps⟩ := invocation_iff.mp run
  have entered := launch_iff.mpr start
  exact ⟨m,entered,alias_count entered,trace_iff.mpr steps,steps.identity,
    fun _ lost => steps.no_relink lost⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ admissible p = true ∧ ∃ t, Invocation strict helper p t

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ArgumentScripts.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,ok,t,ran⟩
    exact ⟨ts,p,l,r,ok,t,invocation_iff.mp ran⟩
  · rintro ⟨ts,p,l,r,ok,t,ran⟩
    exact ⟨ts,p,l,r,ok,t,invocation_iff.mpr ran⟩

theorem paired_iff {helper strict effective} :
    Pass helper strict effective ↔
      ArgumentScripts.Pass helper strict effective ∧ Segmented helper strict effective :=
  ⟨fun p => ⟨pass_iff.mp p,(pass_iff.mp p).segmented⟩,fun h => pass_iff.mpr h.1⟩

theorem cut {helper strict p t} (run : Invocation strict helper p t)
    (xs ys : List Statement) (eq : p.body = xs ++ ys) :
    ∃ m n, Move (launch strict p) fresh m ∧
      Traced strict helper m xs n ∧ Traced strict helper n ys t ∧
      (∀ u, Traced strict helper m xs u → n = u) ∧ n.id = m.id ∧
      ∀ l, l ∈ t.links → l ∈ n.links ∧
        (xs ≠ [] → ∃ o, n.heap.node n.id = some o ∧ WritableAt o l.key) := by
  obtain ⟨m,began,steps⟩ := invocation_iff.mp run
  obtain ⟨n,left,right,unique,same,live⟩ := steps.cuts xs ys eq
  exact ⟨m,n,launch_iff.mpr began,trace_iff.mpr left,trace_iff.mpr right,
    fun _ seen => unique _ (trace_iff.mp seen),same,live⟩

end JsProof.Test262.ArgumentScripts.MapFlow

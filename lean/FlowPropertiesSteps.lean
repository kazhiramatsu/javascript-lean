import FlowPropertiesProbe

/-! The first descriptor and its read are checked in the incoming
    heap. The second descriptor is obtained after the write probe.
    A successful delete must leave the key absent on a live holder. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

def nonEnumerable (i : ObjectId) (k : Key) : Code S :=
  inspect fun h =>
    match (h.node i).bind (fun obj => obj.own k) with
    | none => false
    | some d => !d.enumerable

theorem nonEnumerable_iff (node : h.node i = some o)
    (own : o.own k = some (.data old w false true)) :
    Runs sys (nonEnumerable i k) h () t ↔ ¬ Enumerates h i k ∧ h = t := by
  rw [nonEnumerable,inspect_iff,node,Option.bind_some,own]
  exact ⟨fun run => ⟨hidden node own,run.2⟩,fun ok => ⟨rfl,ok.2⟩⟩

def initial (call : Calls S) (i : ObjectId) (k : Key) (old : Objects.Value) (w : Bool) :
    Code S :=
  seq (descriptor i k old w) (seq (observe call i k old true) (nonEnumerable i k))

theorem initial_iff :
    Runs sys (initial call i k old w) h () t ↔
      ∃ original, h.node i = some original ∧ original.own k = some (.data old w false true) ∧
        Get call h i k (.object i) 1 (.normal old,h) ∧ ¬ Enumerates h i k ∧ h = t := by
  rw [initial,seq_iff]
  constructor
  · rintro ⟨_,first,rest⟩
    obtain ⟨⟨obj,node,own⟩,rfl⟩ := descriptor_iff.mp first
    obtain ⟨_,read,check⟩ := seq_iff.mp rest
    obtain ⟨v,seen,equal⟩ := observe_iff.mp read
    obtain ⟨rfl,rfl⟩ := ordinary_read node own seen
    exact ⟨obj,node,own,seen,(nonEnumerable_iff node own).mp check⟩
  · rintro ⟨obj,node,own,read,hidden,rfl⟩
    exact ⟨_,descriptor_iff.mpr ⟨⟨obj,node,own⟩,rfl⟩,seq_iff.mpr
      ⟨_,observe_iff.mpr ⟨_,read,(same_iff _ _).mpr rfl⟩,
        (nonEnumerable_iff node own).mpr ⟨hidden,rfl⟩⟩⟩

def finish (i : ObjectId) (k : Key) (old : Objects.Value) (w : Bool) : Code S :=
  seq (descriptor i k old w) (seq (remove i k) (missing i k))

theorem finish_iff :
    Runs sys (finish i k old w) h () t ↔
      ∃ restored final, h.node i = some restored ∧
        restored.own k = some (.data old w false true) ∧
        Properties.delete h i k = some (.normal true,t) ∧
        t.node i = some final ∧ final.own k = none := by
  rw [finish,seq_iff]
  constructor
  · rintro ⟨_,first,rest⟩
    obtain ⟨⟨obj,node,own⟩,rfl⟩ := descriptor_iff.mp first
    obtain ⟨_,deleted,checked⟩ := seq_iff.mp rest
    obtain ⟨⟨final,last,gone⟩,rfl⟩ := missing_iff.mp checked
    exact ⟨obj,final,node,own,remove_iff.mp deleted,last,gone⟩
  · rintro ⟨obj,final,node,own,deleted,last,gone⟩
    exact ⟨_,descriptor_iff.mpr ⟨⟨obj,node,own⟩,rfl⟩,seq_iff.mpr
      ⟨_,remove_iff.mpr deleted,missing_iff.mpr ⟨⟨final,last,gone⟩,rfl⟩⟩⟩

def probe (call : Calls S) (i : ObjectId) (k : Key) (old trial : Objects.Value) (w : Bool) :
    Code S :=
  seq (initial call i k old w)
    (seq (writeProbe call i k old trial w) (finish i k old w))

theorem probe_iff :
    Runs sys (probe call i k old trial w) h () t ↔ Probed call h i k old trial w t := by
  rw [probe,seq_iff]
  constructor
  · rintro ⟨_,first,rest⟩
    obtain ⟨obj,node,own,read,hidden,rfl⟩ := initial_iff.mp first
    obtain ⟨ready,write,last⟩ := seq_iff.mp rest
    obtain ⟨restored,final,complete⟩ := finish_iff.mp last
    exact ⟨obj,ready,restored,final,node,own,read,hidden,(write_iff node own).mp write,complete⟩
  · rintro ⟨obj,ready,restored,final,node,own,read,hidden,wrote,last⟩
    exact ⟨_,initial_iff.mpr ⟨obj,node,own,read,hidden,rfl⟩,seq_iff.mpr
      ⟨ready,(write_iff node own).mpr wrote,finish_iff.mpr ⟨restored,final,last⟩⟩⟩

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.nonEnumerable_iff
#print axioms JsProof.Test262.PropertyComposition.initial_iff
#print axioms JsProof.Test262.PropertyComposition.finish_iff
#print axioms JsProof.Test262.PropertyComposition.probe_iff

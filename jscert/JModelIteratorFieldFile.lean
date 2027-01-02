import JModelIteratorFieldTarget
import FlowPropertiesState

/-!
Pass the heap and target selected by the script into the shared write, read-back, restoration and deletion program. The final node and unchanged frame are observable independently of the assertion literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFields
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open ArrayIteratorVM (load)
open IteratorOrigin (initial ready owner constant constant_iff expect expect_iff load_iff)
open IteratorObjects (nextKey tagKey)
open Test262.IteratorProperty (Field Test Observed KeyRead tag_resolved callable
  label target value trial writable)
open Flow.ObjectEffect (normal normal_iff)
variable {x : Source} {u : World} {p : Test262.IteratorProperty.Program}

open Test262.PropertyComposition (probe probe_iff final_heap)
open Test262.Properties (Probed)
variable {d : Destination} {h : World} {e : Flow.Expansion World PropertyComposition.Invocation Unit}

def Probe (p : Test262.IteratorProperty.Program) (d : Destination)
    (e : Flow.Expansion World PropertyComposition.Invocation Unit) (h u : World) : Prop :=
  Flow.VM.Trace e (Flow.VM.start
    (probe getter d.1 d.2 (value p.subject.kind p.field) (trial p.field) p.write) h)
      (Flow.VM.start (.done ()) u)

theorem probe_exact : Probe p d e h u ↔
    Probed getter h d.1 d.2 (value p.subject.kind p.field) (trial p.field) p.write u :=
  Flow.VM.execution_iff.trans probe_iff

def Matches (p : Test262.IteratorProperty.Program) : Prop :=
  (∀ v, p.expected = some v → Objects.Value.primitive v = value p.subject.kind p.field) ∧
    p.write = writable p.field ∧ p.enumerable = false ∧ p.configurable = true

def Runs (p : Test262.IteratorProperty.Program) (u : World) : Prop :=
  ∃ d t, Ends (identify p) (initial p.subject) d t ∧ Matches p ∧ ∀ e, Probe p d e t.heap u

theorem outcome : Runs p u ↔
    Started p.subject ∧ Observed p.subject p.before ∧ Matches p ∧
    Probed getter p.subject.heap (target p.subject.kind p.field) (label p.field)
      (value p.subject.kind p.field) (trial p.field) p.write u := by
  constructor
  · rintro ⟨d,t,selected,fields,ran⟩
    obtain ⟨made,observed,rfl,rfl⟩ := identify_iff.mp selected
    exact ⟨made,observed,fields,probe_exact.mp (ran fun _ => .blocked "unexpected request")⟩
  · rintro ⟨made,observed,fields,ran⟩
    exact ⟨_,_,identify_iff.mpr ⟨made,observed,rfl,rfl⟩,fields,fun _ => probe_exact.mpr ran⟩

theorem terminal (run : Runs p u) :
    let id := target p.subject.kind p.field
    let k := label p.field
    ∃ obj, p.subject.heap.node id = some obj ∧
      obj.own k = some (.data (value p.subject.kind p.field) p.write false true) ∧
      u.node id = some (obj.erase k) ∧
      (∀ other, other ≠ id → u.node other = p.subject.heap.node other) ∧
      (∀ t, Runs p t → u = t) := by
  obtain ⟨obj,node,own,last⟩ := final_heap (outcome.mp run).2.2.2
  subst u
  refine ⟨obj,node,own,Heap.node_setNode node _,fun _ neq => Heap.node_setNode_other _ neq _,?_⟩
  intro t another
  obtain ⟨obj',node',_,last'⟩ := final_heap (outcome.mp another).2.2.2
  cases Option.some.inj (node.symm.trans node')
  exact last'.symm

def Complete (p : Test262.IteratorProperty.Program) : Prop := ∃ u, Runs p u

theorem complete_iff : Complete p ↔ Test262.IteratorProperty.Verified p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨ok,observed,⟨same,attrs⟩,helper⟩ := outcome.mp ran
    exact ⟨ok,tag_resolved _,ok.owner_read,observed,same,attrs,t,helper⟩
  · rintro ⟨ok,_,_,observed,same,attrs,t,helper⟩
    exact ⟨t,outcome.mpr ⟨ok,observed,⟨same,attrs⟩,helper⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    Test262.IteratorProperty.Pass strict src ↔ ∃ a b,
    Accepted sys w (StringRegExpScan.lexCut a b) Test262.IteratorProperty.parse strict src Complete := by
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl complete_iff.symm)

end JsProof.JSCert.Registered.IteratorFields

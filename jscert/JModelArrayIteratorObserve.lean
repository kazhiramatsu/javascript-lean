import JModelArrayIteratorEntry
import Test262ArrayIteratorTag
import FlowClassOrdinaryTag

/-!
Evaluate a direct symbol access on the parent and a borrowed toString
on the iterator. Both start with the same creation plan. The symbol
and both method identities are obtained from ordinary reads. Expected
text is supplied only to the observation, never to the execution plan.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIteratorVM
open Objects Test262
open Test262.StringScripts (World getter proto)
open Test262.ArrayIteratorTag (c heap owner instanceId value operations)
open Test262.PrimitiveHome (key)
open ArrayLengthVM (fire dispatched Read read_iff Run run_iff unique)
open Flow.Linear (Code machine effect insist)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
open Test262.GeneratorMeta (V)
variable {i : ObjectId} {h : World} {out : Outcome StringScripts.State V} {direct : Bool}

def named (holder : ObjectId) : Code World (Objects.Completion V) :=
  normal (load c.kind.globalId (key "Symbol") 3) fun
    | .object symbol =>
      normal (load symbol (key "toStringTag") 3) fun
        | .symbol id => load holder (.symbol id) 1
        | _ => .blocked "expected the tag symbol"
    | _ => .blocked "expected the Symbol object"

def ownTag (i : ObjectId) : Code World (Objects.Completion V) :=
  normal (Flow.PrototypeGraph.objectGet StringCreation.boxes (.object i)) fun
    | .object holder => named holder
    | _ => .blocked "an iterator must have a prototype"

theorem direct_read :
    Runs machine (ownTag instanceId) heap (.normal value) heap := by
  apply normal_iff.mpr
  refine ⟨.object owner,heap,Flow.Linear.runs_iff.mpr ?_,?_⟩
  · rw [Flow.PrototypeGraph.object_effect]
    exact ArrayIteratorTag.direct.1
  · obtain ⟨symbol,read,eq⟩ := ArrayIteratorTag.key_read
    apply normal_iff.mpr
    refine ⟨_,_,loaded symbol,?_⟩
    apply normal_iff.mpr
    refine ⟨_,_,loaded read,?_⟩
    have real := ArrayIteratorTag.direct.2
    rw [eq] at real
    exact loaded real

def getField (i : ObjectId) (k : Key) (v : V) :=
  Flow.OrdinaryAccess.get (fire getter) i k v 3

theorem reads : Flow.OrdinaryTag.Reads machine operations getField :=
  fun i k v => Flow.OrdinaryAccess.get_iff (dispatched getter) i k v 3

def render (i : ObjectId) :=
  Flow.OrdinaryTag.compile operations getField (.object i)

theorem render_iff :
    Run (render i) h out ↔ Tagging.Describes operations h (.object i) out := by
  have valid : Tagging.Ordered operations h (.object i) := by
    intro a t boxed id obj dst handler found regular proxy
    cases proxy
  exact Flow.OrdinaryTag.described reads valid

def borrowed (i : ObjectId) : Code World (Objects.Completion V) :=
  normal (load 0 Conversion.toStringKey 3) fun
    | .object f =>
      normal (load f (key "call") 3) fun
        | .object call =>
          insist (decide (f = 3 ∧ call = c.kind.callId)) (render i)
        | _ => .blocked "missing Function.prototype.call"
    | _ => .blocked "missing Object.prototype.toString"

def text : Bool → V
  | true => value
  | false => Tagging.surround ArrayIterator.tag

theorem borrowed_read :
    Runs machine (borrowed instanceId) heap (.normal (text false)) heap := by
  obtain ⟨toString,call,_,tag⟩ := ArrayIteratorTag.borrowed
  apply normal_iff.mpr
  refine ⟨_,_,loaded toString,?_⟩
  apply normal_iff.mpr
  refine ⟨_,_,loaded call,?_⟩
  dsimp only
  rw [insist,ite_eq_left (decide_eq_true ⟨rfl,rfl⟩)]
  exact Flow.VM.execution_iff.mp (render_iff.mpr tag)

def observe : Bool → ObjectId → Code World (Objects.Completion V)
  | true => ownTag
  | false => borrowed

def Observe (direct : Bool) (out : Outcome StringScripts.State V) :=
  Run ((start c).bind (observe direct)) c.world out

theorem observed (direct : Bool) : Observe direct (.normal (text direct),heap) := by
  apply Flow.VM.execution_iff.mpr
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (entered (ArrayIterator.created c)),?_⟩
  cases direct
  · exact borrowed_read
  · exact direct_read

theorem observe_iff : Observe direct out ↔ out = (.normal (text direct),heap) :=
  ⟨fun ok => unique ok (observed direct),fun eq => eq.symm ▸ observed direct⟩

theorem split (ok : Observe direct out) :
    ∃ a t, Entry c a t ∧ t.node a = some (proto owner) ∧ a ≠ owner ∧
      Run (observe direct a) t out := by
  obtain ⟨a,t,alloc,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp ok)
  have made : Entry c a t := Flow.VM.execution_iff.mpr alloc
  obtain ⟨_,_,_,_,_,node,ne,_⟩ := phases made
  exact ⟨a,t,made,node,ne,Flow.VM.execution_iff.mpr rest⟩

end JsProof.JSCert.Registered.ArrayIteratorVM

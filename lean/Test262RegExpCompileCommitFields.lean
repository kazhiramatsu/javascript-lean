import Test262RegExpCompileCommitInvoke
import Test262IntrinsicOwnMaterialize

/-! Individual flag getters read the newly installed [[OriginalFlags]].
The writable attribute comes from a newly allocated descriptor object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCompileCommit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpRecompile (Machine Parsed runtime)
open Objects.RegExpRecompile (Compiled)
open RegExpIterator (globalId)
open RegExpSource (objectCtor getOwn)
open RegExpRecompile (scope original route)
open RegExpExecArguments (read saw Saw)

def flag (i : ObjectId) (m : Machine) (f : Flag) (b : Bool) : Option Machine := do
  let p ← m.slots i
  if route m i f && decide (p.flags.contains f.unit = b) then some m else none

def FlagRead (i : ObjectId) (m : Machine) (f : Flag) (b : Bool) :=
  ∃ p, m.slots i = some p ∧ p.flags.contains f.unit = b ∧
    Get (StringFlags.getter (scope i (original p))) m.heap i f.key (.object i) 3
      (.normal (.primitive (.flag b)),m.heap)

theorem flagRead (ok : flag i m f b = some t) : FlagRead i m f b ∧ t = m := by
  unfold flag at ok
  obtain ⟨p,slot,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next good =>
    cases done
    obtain ⟨path,bit⟩ := Bool.and_eq_true_iff.mp good
    have seen := of_decide_eq_true bit
    have own : StringFlags.original (scope i (original p)) i = some p.flags := by
      unfold StringFlags.original scope
      dsimp only
      rw [List.find?_cons]
      dsimp only
      rw [show (i == i) = true from Nat.beq_refl i]
      rfl
    refine ⟨⟨p,slot,seen,?_⟩,rfl⟩
    rw [← seen]
    exact StringFlags.flag own f (search_iff.mpr (of_decide_eq_true path))
  next => cases done

def path : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,
   ⟨objectCtor,key "getOwnPropertyDescriptor",.object getOwn⟩]

def writable (i : ObjectId) (m : Machine) (b : Bool) : Option Machine := do
  let o ← m.heap.node i
  let d ← o.own lastKey
  let (j,t) := m.heap.allocate (IntrinsicOwn.materialize 0 d)
  if read t j (key "writable") (.flag b) then some {m with heap := t} else none

def DescriptorRead (i : ObjectId) (m : Machine) (b : Bool) (t : Machine) :=
  ∃ o d j, m.heap.node i = some o ∧ o.own lastKey = some d ∧
    IntrinsicOwn.getOwnDescriptor m.heap i 0 lastKey = some (.normal (.object j),t.heap) ∧
    IntrinsicOwn.Fresh m.heap t.heap 0 j d ∧ Saw t.heap j (key "writable") (.flag b) ∧
    t.slots = m.slots

theorem descriptorRead (ok : writable i m b = some t) : DescriptorRead i m b t := by
  unfold writable at ok
  obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,own,rest⟩ := Assign.bind_some_iff.mp tail
  dsimp only at rest
  split at rest
  next hit =>
    cases rest
    refine ⟨o,d,_,node,own,?_,IntrinsicOwn.created m.heap 0 d,saw hit,rfl⟩
    rw [IntrinsicOwn.getOwnDescriptor,node]
    change some (IntrinsicOwn.fromDescriptor m.heap 0 (o.own lastKey)) = _
    rw [own];rfl
  next => cases rest

end JsProof.Test262.RegExpCompileCommit

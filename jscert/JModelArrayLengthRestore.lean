import JModelArrayLengthRejection

/-!
The partial update is observed even though the definition threw. In
the copied case a fresh descriptor object is allocated in that exact
heap. The retained nonconfigurable index determines the length and
every higher indexed property has disappeared.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.LengthRestore
open Test262 Test262.ArrayLengthRestore
open ArrayLengthVM
open Objects Objects.Arrays
open Assign (lengthKey indexKey)
open DescriptorScripts (attributes)
open Flow.Linear (Code fetch effect)
variable {S : Type} {o next : Object} {n size : Nat} {z : Memory} {many : Bool}
  {p : ArrayLengthRestore.Program} {xs : List Nat}

def chooseField (n : Nat) (w : Bool) (k : Key) (d : Properties.Fields) : Code Object Unit :=
  .read fun o =>
    fetch (Properties.validate o.extensible (o.own k) d) fun actual =>
      fetch (defineSlot o n w k actual) fun next => .write next (.done ())

theorem choose_iff {w : Bool} {k : Key} {d : Properties.Fields} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (chooseField n w k d) o)
      (Flow.VM.start (.done ()) next) ↔ Element o n w k d next := by
  rw [Flow.Linear.trace_iff,← element_iff,chooseField,effect,Flow.Linear.lookup,element]
  cases Properties.validate o.extensible (o.own k) d with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩
  | some actual =>
    change effect (fetch (defineSlot o n w k actual) _) o = _ ↔ defineSlot o n w k actual = _
    cases defineSlot o n w k actual with
    | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩
    | some after =>
      constructor
      · intro eq; cases eq; rfl
      · intro eq; cases eq; rfl

def snapshot (id : ObjectId) (k : Key) : Code (Heap S) (Descriptor × ObjectId) :=
  .read fun h =>
    fetch (h.node id) fun o =>
      fetch (o.own k) fun d =>
        let pair := h.allocate (attributes d)
        .write pair.2 (.done (d,pair.1))

def Snapshot (h : Heap S) (id : ObjectId) (k : Key) (copy : DescriptorCopies.Copy S) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (snapshot id k) h)
    (Flow.VM.start (.done (copy.source,copy.id)) copy.heap)

theorem snapshot_iff {h : Heap S} {id : ObjectId} {k : Key} {copy : DescriptorCopies.Copy S} :
    Snapshot h id k copy ↔ DescriptorCopies.Saved h id k copy := by
  rw [Snapshot,Flow.Linear.trace_iff,snapshot,effect,Flow.Linear.lookup]
  constructor
  · intro ran
    obtain ⟨o,node,ran⟩ := Assign.bind_some_iff.mp ran
    rw [Flow.Linear.lookup] at ran
    obtain ⟨d,own,done⟩ := Assign.bind_some_iff.mp ran
    change some ((d,(h.allocate (attributes d)).1),(h.allocate (attributes d)).2) =
      some ((copy.source,copy.id),copy.heap) at done
    obtain ⟨pair,last⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨src,id'⟩ := Prod.mk.inj pair
    rw [DescriptorCopies.Saved,← src,← id',← last]
    exact ⟨o,node,own,rfl,h.allocate_fresh _,h.node_allocate _,
      fun _ _ hit => Heap.allocate_preserves hit _⟩
  · rintro ⟨o,node,own,eq,_⟩
    refine Assign.bind_some_iff.mpr ⟨o,node,?_⟩
    rw [Flow.Linear.lookup]
    refine Assign.bind_some_iff.mpr ⟨_,own,?_⟩
    rw [eq]
    rfl

def Installed (xs : List Nat) (slot n : Nat) (next : Object) :=
  ∃ o, literal (some 0) (items xs) = some o ∧ lengthOf o = some ((items xs).length,true) ∧
    slot < (items xs).length ∧
    (∀ strict, let h := world o n
      Read ArraySize.inert h 0 lengthKey (.object 0) 3 (.normal (Barrier.value 0),h) ∧
      Run (invoke ops 0 (.assign strict (Barrier.value 0))) h (.normal (Barrier.value 0),h) ∧
      Run (Flow.DescriptorEffect.descriptor ops.descriptor (fire ops.descriptor.call)
        h.nodes.length (.object 2)) h (.normal locked,h)) ∧
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (chooseField (items xs).length true (indexKey slot) locked) o)
      (Flow.VM.start (.done ()) next) ∧ (world o n).setNode 1 next = world next n

theorem installed_iff {slot} : Installed xs slot n next ↔ Prepared xs slot n next := by
  refine exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (and_congr choose_iff Iff.rfl)
  refine forall_congr' fun _ => and_congr read_iff (and_congr invoked_iff ?_)
  rw [run_iff,Flow.Linear.effect_of_implements
    (Flow.DescriptorEffect.descriptor_iff (dispatched ops.descriptor.call) _ _)]

def Checked (h : Memory) : ArrayLengthRestore.Expected → Prop
  | .direct n p =>
    Read ArraySize.inert h 1 lengthKey (.object 1) 3 (.normal (Barrier.value n),h) ∧
    Read ArraySize.inert h 0 lengthKey (.object 0) 3 (.normal (Barrier.value p),h)
  | .copied n e c => ∃ a, Snapshot h 1 lengthKey a ∧
    a.heap.node a.id = some (attributes a.source) ∧ fields (attributes a.source) n e c

theorem checked_iff {obs} : Checked z obs ↔ Observed z obs := by
  cases obs with
  | direct => exact and_congr read_iff read_iff
  | copied => exact exists_congr fun _ => and_congr snapshot_iff Iff.rfl

def Seen (p : ArrayLengthRestore.Program) :=
  ∃ next z, Installed p.ns p.slot p.size next ∧ Denied p.many next p.size z ∧
    Remaining (world next p.size) p.size z ∧ Checked z p.expected

theorem seen_iff : Seen p ↔ ArrayLengthRestore.Verified p :=
  exists_congr fun _ => exists_congr fun _ => and_congr installed_iff
    (and_congr denied_iff (and_congr_right fun _ => checked_iff))

theorem retained (ok : Seen p) :
    ∃ next z after k j d, Installed p.ns p.slot p.size next ∧
      (∀ many, Denied many next p.size z) ∧ Checked z p.expected ∧
      z.node 1 = some after ∧ k.arrayIndex = some j ∧ p.size ≤ j ∧
      d.configurable = false ∧ next.own k = some d ∧ after.own k = some d ∧
      lengthOf after = some (j+1,true) ∧ Fits after (j+1) ∧
      (∀ q i, q.arrayIndex = some i → i < j → after.own q = next.own q) ∧
      (∀ q i, q.arrayIndex = some i → j < i → after.own q = none) := by
  obtain ⟨next,z,ready,denied,⟨o,a,k,j,d,node,final,idx,lo,frozen,old,now,len,fits,keep,gone⟩,read⟩ := ok
  change some next = some o at node
  cases node
  refine ⟨next,z,a,k,j,d,ready,both denied,read,final,idx,lo,frozen,old,now,len,fits,?_,?_⟩
  · intro q i key small
    apply keep q (index_ne_length key)
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨other,otherKey,hi⟩ := eligible_iff.mp bad
    cases Option.some.inj (key.symm.trans otherKey)
    exact Nat.not_le_of_gt small hi
  · exact fun q i key large => gone q (eligible_iff.mpr ⟨i,key,large⟩)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArrayLengthRestore.Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.LengthRestore

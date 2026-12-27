import ObjectArrayDefine
import Test262SearchEffectsRealm

/-! Successful Set, Delete and DefineOwnProperty on the observed keys.
Assignments check inherited accessors. Only writable data or absence is
admitted. Direct definition can shadow an inherited accessor. A descriptor
must be fresh or configurable before it can be replaced. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects

def assignable : Option Found → Bool
  | none | some ⟨_,.data _ true ..⟩ => true
  | _ => false

def write (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option Realm := do
  guard (assignable (← search h i k h.nodes.length))
  let t ← SearchScripts.write (project h) i k v
  return merge h t

def remove (h : Realm) (i : ObjectId) (k : Key) : Option Realm := do
  let o ← h.node i
  guard (!(o.own k).any fun d => !d.configurable)
  return h.setNode i (o.erase k)

def previousGetter : Option Descriptor → Option ObjectId
  | some (.accessor g ..) => g
  | _ => none

def previousSetter : Option Descriptor → Option ObjectId
  | some (.accessor _ s ..) => s
  | _ => none

def previousWritable : Option Descriptor → Bool
  | some (.data _ w ..) => w
  | _ => false

def Member.eval (h : Realm) (old : Option Descriptor) (config : Option Bool) (entry : Member) :
    Option (Descriptor × Realm) := do
  let c := config.getD (old.any Descriptor.configurable)
  let e := old.any Descriptor.enumerable
  match entry with
  | .getter body =>
    let (id,next) := register h body
    return (.accessor (some id) (previousSetter old) e c,next)
  | .setter =>
    let (id,next) := register h (.simple ⟨[],.normal (.scalar (.constant .undef))⟩)
    return (.accessor (previousGetter old) (some id) e c,next)
  | .data term =>
    let (value,next) ← evalTerm h term
    return (.data value (previousWritable old) e c,next)

def updated (o : Object) (k : Key) (d : Descriptor) (array : Bool) : Option Object := do
  if !array then return o.put k d
  guard (k ≠ Assign.lengthKey)
  let (n,w) ← Arrays.lengthOf o
  Arrays.defineSlot o n w k d

def define (h : Realm) (d : Definition) : Option Realm := do
  let (.object i,t) ← evalTerm h d.base | none
  let o ← t.node i
  let old := o.own d.key
  guard ((old.map Descriptor.configurable).getD o.extensible)
  let (desc,next) ← d.member.eval t old d.configurable
  let after ← updated o d.key desc (ArrayScripts.isArray (project next) i)
  return next.setNode i after

def setMethod (h : Realm) (base : Term) (kind : HookName) (program : Program) : Option Realm := do
  let (.object i,t) ← evalTerm h base | none
  guard (ordinary t i)
  let (id,next) := register t (.simple program)
  write next i kind.key (.object id)

variable {h t : Realm} {i : ObjectId} {k : Key} {o after : Object} {d : Descriptor} {array : Bool}

theorem updated_slot (ok : updated o k d array = some after) : after.own k = some d := by
  cases array with
  | false => cases ok; exact Object.own_put _ _ _
  | true =>
    unfold updated at ok
    dsimp only at ok
    obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨n,w⟩,_,done⟩ := Assign.bind_some_iff.mp tail
    exact Arrays.defined_slot done

theorem removed (ok : remove h i k = some t) :
    ∃ old, h.node i = some old ∧ t.node i = some (old.erase k) ∧
      (old.erase k).own k = none ∧ t.extra = h.extra := by
  unfold remove at ok
  obtain ⟨old,existsAt,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨old,existsAt,Heap.node_setNode existsAt _,old.own_erase _,rfl⟩

end JsProof.Test262.SearchEffects

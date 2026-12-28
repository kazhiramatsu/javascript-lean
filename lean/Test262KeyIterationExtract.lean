import Test262KeyIterationUpdate

/-! Object.keys and Object.getOwnPropertyNames share one ordinary
key snapshot. Only the former asks for descriptors. A preceding
receiver for-in can fill a fresh array by pushing the own keys.
Its writes occur during the loop, before taking the snapshot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects
open Values (Text)

inductive API where
  | keys | names
  deriving Repr, Lean.ToExpr

def API.method : API → Enumerate.Method
  | .keys => .enumerable .keys
  | .names => .names

def snapshot (h : World) (i : ObjectId) (api : API) : Option (Enumerate.Trace Context) := do
  let o ← h.node i
  let ks := o.ownKeys
  let first := Enumerate.Event.effect (.keys i (.normal ks))
  match api with
  | .keys =>
    Enumerate.observed h factory (ks.filterMap (Enumerate.visible o)) (first :: Enumerate.queries o i ks)
  | .names => Enumerate.observed h factory (ks.filterMap Enumerate.onlyNames) [first]

theorem exact_snapshot {h : World} {i : ObjectId} {o : Object} (hit : h.node i = some o)
    (api : API) : snapshot h i api = Enumerate.run ops h api.method (.object i) := by
  rw [snapshot,hit]
  cases api with
  | keys => exact (Enumerate.keys hit).symm
  | names => exact (Enumerate.names hit).symm

theorem snapshot_iff {h : World} {i : ObjectId} {api : API} {out} :
    snapshot h i api = some out ↔ (h.node i).isSome = true ∧
      Enumerate.Enumerates ops h api.method (.object i) out := by
  cases got : h.node i with
  | none =>
    rw [snapshot,got]
    constructor
    · intro no; cases no
    · intro no; cases no.1
  | some o =>
    rw [exact_snapshot got,Enumerate.run_iff]
    exact ⟨fun e => ⟨rfl,e⟩,And.right⟩

theorem result_array {h : World} {i j : ObjectId} {api : API} {out}
    (done : snapshot h i api = some out) (ok : out.result = .normal j) :
    ∃ xs prior o, out.events = prior ++ [.array xs j] ∧
      out.heap.node j = some o ∧ o.prototype = some arrayProto ∧
      Arrays.lengthOf o = some (xs.length,true) ∧ o.extensible = true ∧
      ∀ n, n < Arrays.maxLength → o.own (Assign.indexKey n) =
        (Enumerate.element xs n).map Descriptor.fresh :=
  ((snapshot_iff.mp done).2.array ok).shape

def push (h : World) (dest : ObjectId) (name : Text) : Option World := do
  let o ← h.node dest
  let (n,true) ← Arrays.lengthOf o | none
  guard (decide (n < Arrays.maxLength))
  let (true,u) := Arrays.writeElement o n true (Assign.indexKey n) (.primitive (.text name)) | none
  return h.setNode dest u

def copyOwn (source dest : ObjectId) : ForIn.Body Context := fun name h =>
  if owns h source (.string name) then push h dest name else some h

def prior (h : World) (source : ObjectId) (copy : Bool) : Option (Option ObjectId × World) :=
  match copy with
  | false => some (none,h)
  | true => do
    let (dest,t) ← create h (.array [])
    let (_,state) ← ForIn.run (copyOwn source dest) 160 t (ForIn.start source)
    return (some dest,state)

def Prefix (h : World) (source : ObjectId) (copy : Bool) (dest : Option ObjectId)
    (t : World) : Prop :=
  if copy then
    ∃ i u names, dest = some i ∧ create h (.array []) = some (i,u) ∧
      ForIn.Walk (copyOwn source i) u (ForIn.start source) names t
  else dest = none ∧ t = h

theorem prior_sound {h t : World} {source dest copy}
    (ok : prior h source copy = some (dest,t)) : Prefix h source copy dest t := by
  cases copy with
  | false => cases ok; exact ⟨rfl,rfl⟩
  | true =>
    rw [prior] at ok
    obtain ⟨⟨i,u⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨names,after⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨i,u,names,rfl,created,ForIn.sound ran⟩

end JsProof.Test262.KeyIteration

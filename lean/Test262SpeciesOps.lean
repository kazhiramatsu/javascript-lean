import Test262SpeciesGet

/-! Instantiate ArraySpeciesCreate, Construct and CreateDataPropertyOrThrow.
An output object with a locked slot rejects even a same-valued update,
since CreateDataProperty requests configurable true. No inherited setter
is called while defining an output index. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesScripts
open Objects

def establish (h : Realm) (id : ObjectId) (layout : Layout) : Option Realm := do
  let o ← h.node id
  match layout with
  | .setter =>
    let (setter,t) := allocateFunction h 1 .empty
    return t.setNode id (o.put (Assign.indexKey 0) (.accessor none (some setter) false false))
  | .writable => return h.setNode id (o.put (Assign.indexKey 0) (.data .undef true false false))
  | .closed =>
    let node := o.put Assign.lengthKey (.fresh (index 0))
    return h.setNode id {node with extensible := false}

def userConstruct (h : Realm) (id size : Nat) : Option (Outcome State ObjectId) := do
  let body ← entry id h.extra.functions
  let fn ← h.node id
  let some (.data (.object proto) ..) := fn.own prototypeKey | none
  let (target,t) := h.allocate {prototype := some proto}
  let args := [index size]
  let u := note t id (.object target) args
  match body with
  | .species => none
  | .block layout => return (.normal target,← establish u target layout)
  | code =>
    let result ← runBody u (.object target) args code
    Outcome.bind result fun value next =>
      match value with
      | .object other => some (.normal other,next)
      | _ => some (.normal target,next)

/-- Empty handlers forward the new target transparently. In this
fragment every user function has an own data prototype, and bodies
cannot inspect new.target. Other prototype shapes are rejected. -/
def directConstruct (h : Realm) (id size : Nat) :=
  if id = ArrayScripts.arrayCtor then freshArray h size else userConstruct h id size

def construct (h : Realm) (id size : Nat) : Option (Outcome State ObjectId) := do
  match ← resolve h id with
  | none => return (.typeError,h)
  | some base => directConstruct h base size

theorem forwarded_construct {h : Realm} {id base : ObjectId}
    (alive : resolve h id = some (some base)) (size : Nat) :
    construct h id size = directConstruct h base size := by
  rw [construct,alive]
  rfl

theorem revoked_methods {h : Realm} {id : ObjectId}
    (off : resolve h id = some none) (size : Nat) (receiver : V) (args : List V) :
    construct h id size = some (.typeError,h) ∧ invoke h id receiver args = some (.typeError,h) := by
  rw [construct,invoke,off]
  exact ⟨rfl,rfl⟩

def species : ArraySpecies.Ops State where
  current := 0
  isArray := isArray
  kind := kind
  get := get
  fresh := freshArray
  construct := construct

def writable (o : Object) (k : Key) : Bool :=
  match o.own k with
  | some d => d.configurable
  | none => o.extensible

def define (h : Realm) (id i : Nat) (v : V) : Option (Outcome State Unit) := do
  let o ← h.node id
  let key := Assign.indexKey i
  if !(writable o key) then return (.typeError,h)
  if h.extra.arrays.contains id then
    let (size,w) ← Arrays.lengthOf o
    match Arrays.defineSlot o size w key (.fresh v) with
    | none => return (.typeError,h)
    | some next => return (.normal (),h.setNode id next)
  else return (.normal (),h.setNode id (o.put key (.fresh v)))

def base : ArraySearch.Ops State where
  get := get
  has := has
  box := fun _ _ => none
  convert h v := match v with
    | .primitive (.number x) => some (.normal (ArraySearch.truncate x),h)
    | _ => none

def callback (h : Realm) (call : ArrayCallback.Invocation) : Option (Outcome State V) := do
  let .object i := call.callback | none
  invoke h i call.thisArg call.args

def ops : ArrayCallback.Ops State where
  base := base
  callable := callable
  invoke := callback
  allocate := ArraySpecies.create species
  create := define

variable {h t : Realm} {id owner i j n : Nat} {o : Object} {result : Outcome State ObjectId}

theorem allocates_iff :
    ops.allocate h id n = some result ↔ ArraySpecies.Creates species h id n result :=
  ArraySpecies.create_iff

theorem length_first (off : resolve h id = some none) (method : ArrayCallback.Method) (cb : V) :
    ArrayCallback.prepare ops h ⟨method,.object id,cb,none⟩ = some (.typeError,h) := by
  have bad := (no_trap off Assign.lengthKey).1
  rw [ArrayCallback.prepare]
  dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind]
  change ((get h id Assign.lengthKey).bind _) = _
  rw [bad]
  rfl

theorem intrinsic_ignored (yes : isArray h id = some (.normal true,h))
    (found : get h id ArraySpecies.ctorKey = some (.normal (.object owner),t))
    (array : kind t owner = .array 1) (n : Nat) :
    ops.allocate h id n = freshArray t n := by
  exact ArraySpecies.foreign_array (ops := species) yes found array (by decide) n

theorem object_consulted (found : kind h id = .constructor) :
    ArraySpecies.skip species h id = false := by
  rw [ArraySpecies.skip]
  change (match kind h id with | .array r => decide (r ≠ 0) | _ => false) = _
  rw [found]

theorem locked (existsNode : h.node id = some o) {d : Descriptor}
    (present : o.own (Assign.indexKey i) = some d) (fixed : d.configurable = false) (v : V) :
    define h id i v = some (.typeError,h) := by
  rw [define,existsNode]
  dsimp only [Bind.bind,Option.bind]
  have no : writable o (Assign.indexKey i) = false := by rw [writable,present];exact fixed
  rw [no]
  rfl

theorem nonextensible (existsNode : h.node id = some o) (absent : o.own (Assign.indexKey i) = none)
    (closed : o.extensible = false) (v : V) : define h id i v = some (.typeError,h) := by
  rw [define,existsNode]
  dsimp only [Bind.bind,Option.bind]
  rw [writable,absent]
  dsimp only
  rw [closed]
  rfl

theorem barrier (q : ArrayCallback.Loop State) {p : ArrayCallback.Progress} {x : V}
    (bound : q.ops = ops) (target : q.target = some id) (blocked : define h id i x = some (.typeError,h)) :
    q.store h i x p = some (.typeError,h) := by
  rw [ArrayCallback.Loop.store,target]
  dsimp only [Bind.bind,Option.bind]
  rw [bound]
  change (define h id i x).map _ = _
  rw [blocked]
  rfl

end JsProof.Test262.SpeciesScripts

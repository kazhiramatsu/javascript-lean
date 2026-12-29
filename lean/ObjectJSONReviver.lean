import ObjectJSONContext

/-! InternalizeJSONProperty in ECMA-262 (2026) §25.5.2.4 and its
two-argument 2025 projection. All observation and update operations
can return an abrupt completion carrying the last heap. An unsupported
operation or exhausted recursion depth returns none. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reviver
open JsProof.Values (Text)

abbrev Action (S A : Type) := Option (Outcome S A)

structure Ops (S : Type) where
  get : Heap S → ObjectId → Text → Action S Value
  isArray : Heap S → ObjectId → Action S Bool
  length : Heap S → ObjectId → Action S Nat
  keys : Heap S → ObjectId → Action S (List Text)
  remove : Heap S → ObjectId → Text → Action S Bool
  createData : Heap S → ObjectId → Text → Value → Action S Bool
  call : Heap S → ObjectId → Text → Value → Option Context → Action S Value

variable {S A B : Type}

def thenDo (act : Action S A) (next : A → Heap S → Action S B) : Action S B :=
  act.bind fun first => first.bind next

def index (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def names (ops : Ops S) (h : Heap S) (i : ObjectId) : Action S (List Text) :=
  thenDo (ops.isArray h i) fun array t =>
    if array then
      thenDo (ops.length t i) fun n u => some (.normal ((List.range n).map index),u)
    else ops.keys t i

def update (ops : Ops S) (i : ObjectId) (name : Text) (v : Value) (s : Heap S) : Action S Bool :=
  if v = .undef then ops.remove s i name else ops.createData s i name v

abbrev Invocation (S : Type) := Edition → Heap S → ObjectId → Text → Action S Value

def children (ops : Ops S) (visit : Invocation S) (info : Text → Edition) (i : ObjectId) :
    List Text → Heap S → Action S Unit
  | [],s => some (.normal (),s)
  | key::rest,s =>
    thenDo (visit (info key) s i key) fun v t =>
      thenDo (update ops i key v t) fun _ u => children ops visit info i rest u

def descend (ops : Ops S) (visit : Invocation S) (edition : Edition)
    (v : Value) (h : Heap S) : Action S Unit :=
  match v with
  | .primitive _ | .symbol _ => some (.normal (),h)
  | .object i =>
    thenDo (names ops h i) (children ops visit (edition.descend v) i)

def run (ops : Ops S) : Nat → Invocation S
  | 0,_,_,_,_ => none
  | fuel+1,edition,h,holder,k =>
    thenDo (ops.get h holder k) fun v t =>
      thenDo (descend ops (run ops fuel) edition v t) fun _ u =>
        ops.call u holder k v (edition.context v)

def root (proto : ObjectId) (v : Value) := create proto (.string []) v

def start (ops : Ops S) (fuel : Nat) (edition : Edition) (proto : ObjectId)
    (h : Heap S) (v : Value) : Action S Value :=
  let (id,t) := h.allocate (root proto v)
  run ops fuel edition t id []

theorem wrapper (proto : ObjectId) (v : Value) :
    Properties.Applied (fresh proto) (.string []) (.full (.fresh v)) (root proto v) ∧
    (root proto v).prototype = some proto ∧
    (root proto v).own (.string []) = some (.fresh v) ∧
    (root proto v).extensible = true ∧
    (root proto v).properties = [(.string [],.fresh v)] :=
  ⟨created _ _ _,rfl,Object.own_put _ _ _,rfl,rfl⟩

end JsProof.Objects.Reviver

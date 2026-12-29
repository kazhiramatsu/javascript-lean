import ObjectArrayJoin
import ObjectCompound

/-! ECMA-262 §22.1.2.3. Get the raw object and snapshot its length
once. Even null and undefined elements undergo ToString. An omitted
substitution runs no conversion. Calls may change the next lookup. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.StringRaw
open Values (Text)
open Compound (chain Flow chain_iff)

abbrev Ops := ArrayJoin.Ops

def rawKey : Key := .string [114,97,119]

structure Plan where
  source : ObjectId
  count : Nat

variable {S : Type}

def prepare (ops : Ops S) (h : Heap S) (template : Value) : Option (Outcome S Plan) :=
  chain (ArraySearch.toObject ops.base h template) fun cooked a =>
  chain (ops.base.get a cooked rawKey) fun raw b =>
  chain (ArraySearch.toObject ops.base b raw) fun i c =>
  chain (ArrayJoin.measure ops c i) fun count t =>
    some (.normal ⟨i,count⟩,t)

def Prepared (ops : Ops S) (h : Heap S) (template : Value) : Outcome S Plan → Prop :=
  Flow (ArraySearch.toObject ops.base h template) fun cooked a =>
  Flow (ops.base.get a cooked rawKey) fun raw b =>
  Flow (ArraySearch.toObject ops.base b raw) fun i c =>
  Flow (ArrayJoin.measure ops c i) fun count t out =>
    (.normal ⟨i,count⟩,t) = out

def addText (ops : Ops S) (h : Heap S) (v : Value) (a : Text) : Option (Outcome S Text) :=
  chain (ops.text h v) fun s t =>
    (ArrayJoin.append a s).map fun b => (.normal b,t)

def Appended (ops : Ops S) (h : Heap S) (v : Value) (a : Text) : Outcome S Text → Prop :=
  Flow (ops.text h v) fun s t out =>
    a.length + s.length ≤ 9007199254740991 ∧ (.normal (a ++ s),t) = out

def piece (ops : Ops S) (h : Heap S) (source k : Nat) (a : Text) : Option (Outcome S Text) :=
  chain (ops.base.get h source (Assign.indexKey k)) fun v t => addText ops t v a

def Piece (ops : Ops S) (h : Heap S) (source k : Nat) (a : Text) : Outcome S Text → Prop :=
  Flow (ops.base.get h source (Assign.indexKey k)) fun v t => Appended ops t v a

def substitution (ops : Ops S) (h : Heap S) (remaining : Nat) (args : List Value) (a : Text) : Option (Outcome S Text) :=
  match remaining,args with
  | 0,_ | _,[] => some (.normal a,h)
  | _+1,x::_ => addText ops h x a

def Substituted (ops : Ops S) (h : Heap S) (remaining : Nat) (args : List Value)
    (a : Text) (out : Outcome S Text) : Prop :=
  match remaining,args with
  | 0,_ | _,[] => (.normal a,h) = out
  | _+1,x::_ => Appended ops h x a out

def advance (ops : Ops S) (h : Heap S) (source k remaining : Nat) (args : List Value) (a : Text) :=
  chain (piece ops h source k a) fun b t => substitution ops t remaining args b

def Advanced (ops : Ops S) (h : Heap S) (source k remaining : Nat) (args : List Value)
    (a : Text) : Outcome S Text → Prop :=
  Flow (piece ops h source k a) fun b t => Substituted ops t remaining args b

variable {ops : Ops S} {h : Heap S} {v : Value} {p : Outcome S Plan}
  {a : Text} {out : Outcome S Text} {source k n : Nat} {args : List Value}

theorem prepare_iff : prepare ops h v = some p ↔ Prepared ops h v p := by
  exact chain_iff fun _ _ _ => chain_iff fun _ _ _ => chain_iff fun _ _ _ =>
    chain_iff fun _ _ _ => Option.some.injEq _ _ |>.to_iff

theorem addText_iff : addText ops h v a = some out ↔ Appended ops h v a out := by
  refine chain_iff fun s t r => ?_
  rw [ArrayJoin.append]
  split
  next room => exact ⟨fun eq => ⟨room,Option.some.inj eq⟩,fun ok => congrArg some ok.2⟩
  next full => exact ⟨fun bad => (by cases bad),fun ok => False.elim (full ok.1)⟩

theorem piece_iff : piece ops h source k a = some out ↔ Piece ops h source k a out :=
  chain_iff fun _ _ _ => addText_iff

theorem substitution_iff : substitution ops h n args a = some out ↔ Substituted ops h n args a out := by
  cases n <;> cases args
  · exact (Option.some.injEq _ _).to_iff
  · exact (Option.some.injEq _ _).to_iff
  · exact (Option.some.injEq _ _).to_iff
  · exact addText_iff

theorem advance_iff : advance ops h source k n args a = some out ↔
    Advanced ops h source k n args a out := chain_iff fun _ _ _ => substitution_iff

end JsProof.Objects.StringRaw

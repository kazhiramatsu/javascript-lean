import Test262KeyedCombineOverrides

/-!
Bindings preserve object identity. Projections read an actual method,
class prototype and prototype chain. Identity comparison is limited to
objects where strict equality agrees with object identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

def eval (s : State) : Expr → Option (V × State)
  | .literal d => some (.primitive d,s)
  | .localVar x => do return (← ObjectBox.lookup s.heap x,s)
  | .array xs => KeyedTable.dense s (xs.map Value.primitive)
  | .construct c xs => KeyedTable.construct s c xs
  | .adder => do return (← ObjectBox.read s.heap (KeyedTable.proto .set) (key "add"),s)
  | .combine c => combine s c

def Evaluated (s : State) (v : V) (t : State) : Expr → Prop
  | .literal d => v = .primitive d ∧ t = s
  | .localVar x => ObjectBox.lookup s.heap x = some v ∧ t = s
  | .array xs => KeyedTable.dense s (xs.map Value.primitive) = some (v,t)
  | .construct c xs => KeyedTable.Constructed s c xs v t
  | .adder => ClassBoxed.Data s.heap (KeyedTable.proto .set) (key "add") v ∧ t = s
  | .combine c => Combined s c v t

def target (s : State) (derived : Bool) : Option ObjectId := do
  if derived then
    let (_,cls) ← s.cls
    return cls.ctor
  return KeyedTable.ctor .set

def membership (s : State) (x : String) (derived : Bool) : Option Bool := do
  let i ← KeyedTable.bound s x
  let ctor ← target s derived
  let .object p ← ObjectBox.read s.heap ctor (key "prototype") | none
  Lineage.contains s.heap i p

def Member (s : State) (x : String) (derived yes : Bool) :=
  ∃ i ctor p, ObjectBox.lookup s.heap x = some (.object i) ∧ target s derived = some ctor ∧
    ClassBoxed.Data s.heap ctor (key "prototype") (.object p) ∧
    Lineage.contains s.heap i p = some yes

def identical (s : State) (x y : String) : Option Bool := do
  let a ← KeyedTable.bound s x
  let b ← KeyedTable.bound s y
  return decide (a = b)

def Identical (s : State) (x y : String) (yes : Bool) :=
  ∃ a b, ObjectBox.lookup s.heap x = some (.object a) ∧
    ObjectBox.lookup s.heap y = some (.object b) ∧ decide (a = b) = yes

variable {s t : State} {e : Expr} {v : V} {derived yes : Bool} {x y : String}

theorem eval_sound (ok : eval s e = some (v,t)) : Evaluated s v t e := by
  cases e with
  | literal _ => cases ok;exact ⟨rfl,rfl⟩
  | localVar _ =>
    obtain ⟨_,read,done⟩ := unpack ok
    cases done;exact ⟨read,rfl⟩
  | array _ => exact ok
  | construct _ _ => exact KeyedTable.construct_iff.mp ok
  | adder =>
    obtain ⟨_,read,done⟩ := unpack ok
    cases done;exact ⟨ClassBoxed.data_iff.mp read,rfl⟩
  | combine _ => exact combine_sound ok

theorem membership_iff : membership s x derived = some yes ↔ Member s x derived yes := by
  constructor
  · intro ok
    obtain ⟨_,obj,ok⟩ := unpack ok
    obtain ⟨_,ctor,ok⟩ := unpack ok
    obtain ⟨p,proto,ok⟩ := unpack ok
    cases p <;> try contradiction
    exact ⟨_,_,_,KeyedTable.bound_iff.mp obj,ctor,ClassBoxed.data_iff.mp proto,ok⟩
  · rintro ⟨_,_,_,obj,ctor,proto,walk⟩
    exact repack (KeyedTable.bound_iff.mpr obj) (repack ctor (repack proto.1 walk))

theorem identical_iff : identical s x y = some yes ↔ Identical s x y yes := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,done⟩ := unpack ok
    cases done;exact ⟨_,_,KeyedTable.bound_iff.mp a,KeyedTable.bound_iff.mp b,rfl⟩
  · rintro ⟨_,_,a,b,rfl⟩
    exact repack (KeyedTable.bound_iff.mpr a) (repack (KeyedTable.bound_iff.mpr b) rfl)
end JsProof.Test262.KeyedCombine

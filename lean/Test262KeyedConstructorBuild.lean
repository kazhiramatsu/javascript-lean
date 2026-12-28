import Test262KeyedConstructorRead

/-!
Install an indexed getter over an existing configurable array element,
assign the factory on its source and replace a prototype method only
by an ordinary successful write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

open CompoundAccess (plain)
open ObjectBox (World)

def patch (h : World) (id : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set plain.calls h id k v (.object id) h.nodes.length | none
  return t

def Patched (h : World) (id : ObjectId) (k : Key) (v : V) (t : World) :=
  Objects.Set plain.calls h id k v (.object id) h.nodes.length (.normal true,t)

def args (p : Pair) : List V := [.primitive (.text p.first),.primitive (.text p.second)]
def getter (fn : ObjectId) := Descriptor.accessor (some fn) none true true

structure Access where
  item : ObjectId
  method : ObjectId
  error : ErrorName

def install (h : World) (p : Pair) : Option (Access × World) := do
  let o ← Arrays.literal (some ObjectBox.Brand.array.prototype) ((args p).map some)
  let (id,t) := h.allocate o
  let (fn,u) := t.allocate (ObjectBox.functionObject 0)
  let z ← ClassBuild.define u id (Assign.indexKey p.index) (getter fn)
  return (⟨id,fn,p.error⟩,z)

def Installed (h : World) (p : Pair) (a : Access) (z : World) :=
  ∃ o i t fn u,
    Arrays.literal (some ObjectBox.Brand.array.prototype) ((args p).map some) = some o ∧
    h.allocate o = (i,t) ∧ t.allocate (ObjectBox.functionObject 0) = (fn,u) ∧
    ClassDefinition.Defined u i (Assign.indexKey p.index) (getter fn) z ∧
    a = ⟨i,fn,p.error⟩

def declared (h : World) : Option Pair → Option (Option Access × World)
  | none => some (none,h)
  | some p => do
    let (a,t) ← install h p
    return (some a,t)

def iteratorKey := Key.symbol Symbols.Constant.iterator.id

structure Source where
  id : ObjectId
  method : Option ObjectId

def prepare (h : World) : Factory → Option (Source × World)
  | .blank =>
    let (i,t) := h.allocate KeyedTable.object
    some (⟨i,none⟩,t)
  | .undefined =>
    let (i,t) := h.allocate (KeyedTable.object.put iteratorKey (.fresh .undef))
    some (⟨i,none⟩,t)
  | .custom .. => do
    let (i,t) := h.allocate KeyedTable.object
    let (fn,u) := t.allocate (ObjectBox.functionObject 0)
    return (⟨i,some fn⟩,← patch u i iteratorKey (.object fn))

def methodKey (b : Brand) := key (KeyedTable.adder b).label

def overrideMethod (h : World) : Option (Brand × ErrorName) →
    Option (Option (ObjectId × ErrorName) × World)
  | none => some (none,h)
  | some (b,e) => do
    let (fn,t) := h.allocate (ObjectBox.functionObject 0)
    return (some (fn,e),← patch t (KeyedTable.proto b) (methodKey b) (.object fn))

structure Scope where
  factory : Factory
  source : Source
  pair : Option Access
  adder : Option (ObjectId × ErrorName)

def build (h : World) (plan : Setup) : Option (Scope × World) := do
  let (pair,t) ← declared h plan.pair
  let (source,u) ← prepare t plan.source
  let (setter,z) ← overrideMethod u plan.patch
  return (⟨plan.source,source,pair,setter⟩,z)

def Built (h : World) (plan : Setup) (scope : Scope) (z : World) :=
  ∃ pair source adder t u,
    declared h plan.pair = some (pair,t) ∧ prepare t plan.source = some (source,u) ∧
    overrideMethod u plan.patch = some (adder,z) ∧
    scope = ⟨plan.source,source,pair,adder⟩

variable {h t : World} {id : ObjectId} {k : Key} {v : V} {p : Pair}
  {plan : Setup} {scope : Scope} {a : Access}

theorem patched_iff : patch h id k v = some t ↔ Patched h id k v t := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,did,done⟩ := unpack ok
    cases out with
    | normal b => cases b <;> cases done;exact set_iff.mpr did
    | _ => cases done
  · intro ok;exact repack (set_iff.mp ok) rfl

theorem installed (ok : install h p = some (a,t)) : Installed h p a t := by
  obtain ⟨_,made,rest⟩ := unpack ok
  obtain ⟨_,wrote,done⟩ := unpack rest
  cases done
  exact ⟨_,_,_,_,_,made,rfl,rfl,ClassBuild.define_iff.mp wrote,rfl⟩

theorem built (ok : build h plan = some (scope,t)) : Built h plan scope t := by
  obtain ⟨⟨_,_⟩,pair,rest⟩ := unpack ok
  obtain ⟨⟨_,_⟩,source,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,adder,done⟩ := unpack rest
  cases done
  exact ⟨_,_,_,_,_,pair,source,adder,rfl⟩
end JsProof.Test262.KeyedConstructor

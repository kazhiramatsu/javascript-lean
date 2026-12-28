import ObjectResourceRegister
import ObjectGlobalVar
import Test262ResourcePromise
import Test262ResourceMetadata
import Test262IntrinsicOwnMaterialize

/-! Projection of an ordinary fresh realm. Heap locations 3 and 4
hold the selected intrinsic constructor and its prototype. Symbol keys
0 and 1 denote the two well-known disposal symbols. All subsequent
allocations use the ordinary fresh-object supply. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

abbrev Family := Resources.Kind

def marker : Family → SymbolId
  | .sync => 0
  | .async => 1

def plain : Object := {prototype := some 0}
def fn : Object := {prototype := some 1}
def native (i : ObjectId) := Descriptor.data (.object i) true false true
def fixed (x : V) := Descriptor.data x false false false
def accessor := Descriptor.accessor (some 5) none false true

def global (k : Family) : Object :=
  {plain with properties := [(key k.name,native 3),(key "Object",native 15),
    (key "Promise",native 18),(key "Symbol",native 19),(key "TypeError",native 20),
    (key "ReferenceError",native 21),(key "undefined",fixed .undef)]}

def ctor (i : ObjectId) := fn.put (key "prototype") (fixed (.object i))

def holder (k : Family) : Object :=
  {plain with properties := [(key "constructor",native 3),(key "disposed",accessor),
    (key k.dispose,native 6),(key "move",native 7),(key "use",native 8),
    (key "defer",native 9),(key "adopt",native 10),(.symbol (marker k),native 6)]}

def prototypeOf (i : ObjectId) := plain.put (key "constructor") (native i)

def objectCtor : Object :=
  {fn with properties := [(key "prototype",fixed (.object 0)),(key "isExtensible",native 16),
    (key "getPrototypeOf",native 17)]}

def symbols : Object :=
  {fn with properties := [(key "dispose",fixed (.symbol 0)),(key "asyncDispose",fixed (.symbol 1))]}

def initial (k : Family) : World :=
  ⟨[{},plain,global k,ctor 4,holder k,fn,fn,fn,fn,fn,fn,
    prototypeOf 18,prototypeOf 20,prototypeOf 21,plain,objectCtor,fn,fn,ctor 11,symbols,ctor 12,ctor 13,fn],
    {store := {functions := [1,3,5,6,7,8,9,10,15,16,17,18,19,20,21]}}⟩

def getter (k : Family) (x : V) (h : World) : Outcome (Resources.Slots ResourcePromise.Data) V :=
  match Resources.disposed k x h with
  | .normal b => (.normal (flag b),h)
  | .typeError => (.typeError,h)
  | .throwValue e => (.throwValue e,h)

def calls (k : Family) : Calls (Resources.Slots ResourcePromise.Data) :=
  fun id thisArg _ h => if id = 5 then getter k thisArg h else (.typeError,h)

def callable (h : World) (i : ObjectId) :=
  h.extra.store.functions.contains i

def makeFunction (async : Bool) (h : World) : ObjectId × World :=
  let (i,t) := h.allocate {prototype := some (if async then 22 else 1)}
  let store := {t.extra.store with functions := i :: t.extra.store.functions}
  (i,{t with extra := {t.extra with store := store}})

theorem marked (async : Bool) (h : World) :
    let (i,t) := makeFunction async h
    h.node i = none ∧ callable t i = true ∧ t.extra.stacks = h.extra.stacks ∧
      t.extra.store.jobs = h.extra.store.jobs := by
  refine ⟨h.allocate_fresh {prototype := some (if async then 22 else 1)},?_,rfl,rfl⟩
  exact List.contains_cons.trans ((congrArg (fun b =>
    b || h.extra.store.functions.contains h.nodes.length) (Nat.beq_refl _)).trans (Bool.true_or _))

def hooks (k : Family) : Resources.Lookup ResourcePromise.Data :=
  ⟨marker,calls k,callable⟩

def load (k : Family) (h : World) (base : ObjectId) (name : String) : Option V := do
  let (.normal x,_) ← get (calls k) h base (key name) (.object base) h.nodes.length | none
  return x

def Reads (k : Family) (h : World) (i : ObjectId) (name : String) (x : V) :=
  Get (calls k) h i (key name) (.object i) h.nodes.length (.normal x,h)

theorem unchanged (k : Family) (h : World) (i : ObjectId) (x : V) (args : List V) :
    (calls k i x args h).2 = h := by
  unfold calls
  split
  · unfold getter
    cases Resources.disposed k x h <;> rfl
  · rfl

theorem load_iff {k : Family} {h : World} {i name x} :
    load k h i name = some x ↔ Reads k h i name x := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,read,last⟩ := Assign.bind_some_iff.mp ok
    have same : t = h := by
      obtain ⟨hit,_,action⟩ := get_iff.mpr read
      generalize hit.map Found.descriptor = field at action
      generalize eq : (c,t) = pair at action
      have kept : pair.2 = h := by
        cases action with
        | getter => exact unchanged ..
        | _ => rfl
      exact (congrArg Prod.snd eq).trans kept
    subst t
    cases c <;> cases last
    exact get_iff.mpr read
  · intro seen
    rw [load,get_iff.mp seen]
    rfl

theorem inherited {k : Family} {h : World} {i : ObjectId}
    (node : h.node i = some {prototype := some 4}) (base : h.node 4 = some (holder k)) :
    Get (calls k) h i (key "disposed") (.object i) 2 (getter k (.object i) h) := by
  refine ⟨some ⟨4,accessor⟩,Search.parent node rfl rfl (Search.own base ?_),?_⟩
  · cases k <;> rfl
  · exact Objects.Read.getter (call := calls k) (g := 5) (s := none) (e := false) (c := true)

theorem symbolAlias (k : Family) :
    (holder k).own (key k.dispose) = (holder k).own (.symbol (marker k)) ∧
      (holder k).own (key k.dispose) = some (native 6) := by
  cases k <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.ResourceStack

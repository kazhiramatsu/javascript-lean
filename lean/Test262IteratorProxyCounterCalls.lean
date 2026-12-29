import Test262IteratorProxyCounterSet
import Test262IteratorEager
import ObjectIteratorProxyEager

/-! User-defined Counter.next reads a numeric value from this.
In the yielding branch it writes the sum before allocating a result
containing the old value. On exhaustion it never calls [[Set]]. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyCounter
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root allocate Response stuck)
open IteratorTrap (Graph observe wrap)
open IteratorInputs (callback userNext)
open IteratorEager (FunctionBody)
open IteratorResult (valueKey doneKey)
open JsProof.Test262.Compound.ArithmeticNumber (sum)

def number (x : Number) := Objects.Value.primitive (.number x)

def setup (initial : Nat) : Option (Graph × Memory) := do
  let (c,h) := observe IteratorInputs.start
  let (cls,t) ← IteratorLazy.declare h none
  let (i,z) ← IteratorLazy.create t cls none
  let (.normal true,u) ← Proxies.ordinaryDefine .fresh valueKey (number (.ofNat initial)) z i
    | none
  return wrap c u i

def Prepared (initial : Nat) (g : Graph) (h : Memory) :=
  ∃ c t cls u i z w, observe IteratorInputs.start = (c,t) ∧ IteratorLazy.Declared t none cls u ∧
    IteratorLazy.Created u cls none i z ∧
    Proxies.ordinaryDefine .fresh valueKey (number (.ofNat initial)) z i = some (.normal true,w) ∧
    wrap c w i = (g,h)

theorem prepared {initial g h} (ok : setup initial = some (g,h)) : Prepared initial g h := by
  unfold setup at ok
  cases first : observe IteratorInputs.start with
  | mk c t =>
    rw [first] at ok
    obtain ⟨⟨cls,u⟩,declared,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,z⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨result,defined,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      exact ⟨c,t,cls,u,i,z,_,first,IteratorLazy.declared declared,IteratorLazy.created made,
        defined,Option.some.inj rest⟩
    · cases rest

def done : Object :=
  {prototype := some root,properties := [(doneKey,.fresh (.primitive (.flag true)))]}

def item (x : Number) : Object :=
  {prototype := some root,properties := [(doneKey,.fresh (.primitive (.flag false))),
    (valueKey,.fresh (number x))]}

def retrieve (g : Graph) (h : Memory) :=
  Proxies.get (proxy g) IteratorInputs.hooks.call h g.proxy valueKey (.object g.proxy)

def store (g : Graph) (h : Memory) (v : Number) :=
  Proxies.set (proxy g) IteratorInputs.hooks.call h g.proxy valueKey (number v) (.object g.proxy)

def advance (g : Graph) (limit : Nat) (h : Memory) : Option Response := do
  let (.normal (.primitive (.number x)),t) ← retrieve g h | none
  if x.lt (.ofNat limit) then
    let y ← sum x (.ofNat 1)
    let (.normal true,u) ← store g t y | none
    return allocate u (item x)
  else return allocate t done

inductive Advanced (g : Graph) (limit : Nat) (h : Memory) : Response → Prop where
  | exhausted : retrieve g h = some (.normal (number x),t) →
      x.lt (.ofNat limit) = false → Advanced g limit h (allocate t done)
  | yielded : retrieve g h = some (.normal (number x),t) →
      x.lt (.ofNat limit) = true → sum x (.ofNat 1) = some y →
      store g t y = some (.normal true,u) → Advanced g limit h (allocate u (item x))

theorem advanced_iff {g limit h out} : advance g limit h = some out ↔ Advanced g limit h out := by
  constructor
  · intro ok
    obtain ⟨result,first,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      split at rest
      next less =>
        obtain ⟨y,added,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨result,stored,rest⟩ := Assign.bind_some_iff.mp rest
        split at rest
        next eq =>
          cases eq
          cases rest
          exact .yielded first less added stored
        · cases rest
      next large =>
        cases rest
        exact .exhausted first (Bool.eq_false_iff.mpr large)
    · cases rest
  · intro proof
    cases proof with
    | exhausted read ge =>
      refine Assign.bind_some_iff.mpr ⟨_,read,?_⟩
      dsimp only [number]
      rw [ge]
      rfl
    | yielded read lt add set =>
      refine Assign.bind_some_iff.mpr ⟨_,read,?_⟩
      dsimp only [number]
      rw [ite_eq_left lt]
      exact Assign.bind_some_iff.mpr ⟨_,add,Assign.bind_some_iff.mpr ⟨_,set,rfl⟩⟩

def call (g : Graph) (limit : Nat) (f : FunctionBody) : Calls Cell := fun id self args h =>
  if id = userNext then
    if self = .object g.proxy ∧ args = [] then (advance g limit h).getD (stuck h) else stuck h
  else if id = callback ∧ self = .undef then (IteratorEager.response h f args).getD (stuck h)
  else stuck h

def context (g : Graph) (limit : Nat) (f : FunctionBody) :=
  { IteratorInputs.context with hooks := {IteratorInputs.hooks with call := call g limit f} }

end JsProof.Test262.IteratorProxyCounter

import Test262AsyncYieldMethodObject
import ObjectDescriptor

/-!
A sync fallback after poisoning both symbol accessors of AsyncIteratorPrototype. Property definition distinguishes a new non-configurable accessor from replacement of a configurable data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open Objects
open GeneratorMeta (key)

/-- Project the intrinsic path and adapter identities to the slots
needed by this script. The empty array, its iterator and the async
wrapper have separate prototype chains. -/
def intrinsics (prior : List Event) : Store :=
  ⟨[{prototype := some 1},
    {properties := [(key "constructor",.data (.object 2) false false true),
                    (key "prototype",.data (.object 3) false false true)]},
    {properties := [(key "prototype",.data (.object 1) false false false)]},
    {prototype := some 4},
    {properties := [(asyncKey,.data (.object 12) true false true)]},
    {prototype := some 6},
    {properties := [(syncKey,.data (.object 13) true false true)]},
    {prototype := some 8},
    {properties := [(key "next",.data (.object 14) true false true)]},
    {prototype := some 10},
    {prototype := some 4,properties := [(key "next",.data (.object 15) true false true)]}],prior⟩

def locate (h : Store) : Option (Nat × Store) := do
  let (.object ctor,h) ← normal (read h 0 (key "constructor")) | none
  let (.object fn,h) ← normal (read h ctor (key "prototype")) | none
  let (.object gen,h) ← normal (read h fn (key "prototype")) | none
  let parent ← (← h.node gen).prototype
  return (parent,h)

def poison (h : Store) (id : Nat) (k : Key) (getterId : Nat) : Option Store := do
  let obj ← h.node id
  let desc ← Properties.validate obj.extensible (obj.own k) {getter := some (some getterId)}
  return h.setNode id (obj.put k desc)

def install (prior : List Event) : Option Store := do
  let (proto,h) ← locate (intrinsics prior)
  let h ← poison h proto syncKey 20
  poison h proto asyncKey 21

def polluted (prior : List Event) : Store :=
  (intrinsics prior).setNode 4 {properties :=
    [(asyncKey,.accessor (some 21) none false true),(syncKey,.accessor (some 20) none false false)]}

theorem installed (prior : List Event) : install prior = some (polluted prior) := rfl

/-- Counterfactual reads on the wrapper would invoke the inherited
getters. These are real abrupt completions even in the projected heap. -/
theorem poisoned (prior : List Event) :
    read (polluted prior) 9 syncKey =
      some (.throwValue (.object 100),emit (polluted prior) (.forbidden 20)) ∧
    read (polluted prior) 9 asyncKey =
      some (.throwValue (.object 101),emit (polluted prior) (.forbidden 21)) :=
  ⟨rfl,rfl⟩

def emptyStep : AsyncFromSync.Step :=
  AsyncFromSync.adapter ⟨.object (.values true (.plain .undef)),.absent,.absent⟩
    ⟨.next,some .undef⟩

/-- GetIterator checks both symbols on the original array. The cached
methods are the exact intrinsic methods of ArrayIteratorPrototype and
AsyncFromSyncIteratorPrototype. Neither is a symbol lookup. -/
def acquire (h : Store) : Option Store := do
  let (.primitive .undef,h) ← normal (read h 5 asyncKey) | none
  let (.object 13,h) ← normal (read h 5 syncKey) | none
  let (.object 14,h) ← normal (read h 7 (key "next")) | none
  let (.object 15,h) ← normal (read h 9 (key "next")) | none
  let .item .undef true := emptyStep.result | none
  return emit h .adapter

theorem unobserved (prior : List Event) :
    (install prior).bind acquire = some (emit (polluted prior) .adapter) := rfl

theorem one_wrap : emptyStep.events =
    [.call ⟨.next,some .undef⟩,.readDone,.readValue,.promiseResolve (.plain .undef),
     .pause (.wrapper (.item .undef true))] := rfl

end JsProof.Test262.AsyncYieldMethod

import Test262FunctionOriginChain

/-!
Dynamic functions capture the creator realm independently of the
prototype selected by newTarget. Generator bodies remain suspended until
the first next. Counters use exact integers within the safe Number range.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Brand.inherits (b target : Brand) : Bool :=
  decide (b = target) || decide (target = .object) ||
    (decide (b = .generatorFunction) && decide (target = .function))

-- Reachability is projected to the accessible built-in prototype names.
-- The iterator prototype between %GeneratorPrototype% and Object.prototype
-- is unobservable in these assertions.
def Link.reaches (r : RealmId) (brand : Brand) : Link → Bool
  | .intrinsic owner k | .allocated _ owner k =>
    decide (owner = r) && k.inherits brand

abbrev Counters := List (RealmId × Nat)

def counter (r : RealmId) : Counters → Option Nat
  | [] => none
  | (i,n)::xs => if r = i then some n else counter r xs

def Body.run (r : RealmId) (before : Counters) : Body → Option Counters
  | .empty => some before
  | .increment => do
    let n ← counter r before
    guard (n < 9007199254740991)
    return (r,n+1)::before

structure Factory where
  kind : Mode
  creator : RealmId
  parent : Link
  body : Body
  replaced : Option Literal := none
  deriving Repr

def compiled (kind : Mode) (creator : RealmId) (c : Chain) (v : Option Literal)
    (body : Body) : Factory :=
  ⟨kind,creator,c.choose v kind.base,body,none⟩

def evaluated (creator : RealmId) : Factory :=
  ⟨.generator,creator,.intrinsic creator .generatorFunction,.empty,none⟩

def Factory.prototype (x : String) (f : Factory) : Link :=
  .allocated x f.creator f.kind.instanceBase

def Factory.parentOfPrototype (f : Factory) : Option Link :=
  if f.replaced.isSome then none else some (.intrinsic f.creator f.kind.instanceBase)

def Factory.forInstance (x : String) (f : Factory) : Link :=
  if f.replaced.isSome then .intrinsic f.creator f.kind.instanceBase
  else f.prototype x

structure Iterator where
  parent : Link
  creator : RealmId
  pending : Option Body
  deriving Repr

def Factory.call (x : String) (f : Factory) : Option Iterator := do
  guard (decide (f.kind = .generator))
  return ⟨f.forInstance x,f.creator,some f.body⟩

def Factory.construct (x : String) (before : Counters) (f : Factory) :
    Option (Link × Counters) := do
  guard (decide (f.kind = .ordinary))
  return (f.forInstance x,← f.body.run f.creator before)

def Iterator.advance (before : Counters) (g : Iterator) : Option (Iterator × Counters) := do
  match g.pending with
  | none => return (g,before)
  | some body => return ({g with pending := none},← body.run g.creator before)

theorem compile_origins (k : Mode) (r : RealmId) (c : Chain) (v : Option Literal)
    (body : Body) :
    let f := compiled k r c v body
    Select c v k.base f.parent ∧ f.creator = r ∧
      f.parentOfPrototype = some (.intrinsic r k.instanceBase) :=
  ⟨select_iff.mp rfl,rfl,rfl⟩

theorem generated_parent (k : Mode) (r : RealmId) (c : Chain) (value : Literal)
    (body : Body) :
    (compiled k r c (some value) body).parent = .intrinsic c.realm k.base :=
  recursive_fallback c value k.base

theorem distinct_realms (k : Mode) (r : RealmId) (c : Chain) (v : Literal)
    (body : Body) (different : r ≠ c.realm) :
    (compiled k r c (some v) body).parent ≠ .intrinsic r k.base ∧
    (compiled k r c (some v) body).parentOfPrototype ≠
      some (.intrinsic c.realm k.instanceBase) := by
  rw [generated_parent]
  constructor
  · intro eq
    exact different (Link.intrinsic.inj eq).1.symm
  · intro eq
    exact different (Link.intrinsic.inj (Option.some.inj eq)).1

theorem direct_fallback (r : RealmId) (x : String) (v : Literal) :
    Factory.call x {evaluated r with replaced := some v} =
      some ⟨.intrinsic r .generator,r,some .empty⟩ := rfl

theorem deferred (r : RealmId) (x : String) (c : Chain) (v : Option Literal)
    (body : Body) :
    (compiled .generator r c v body).call x =
      some ⟨.allocated x r .generator,r,some body⟩ := rfl

theorem generator_once {g : Iterator} {before next after}
    (step : g.advance before = some (next,after)) :
    next.pending = none ∧ next.advance after = some (next,after) := by
  rw [Iterator.advance] at step
  cases state : g.pending <;> rw [state] at step
  case none =>
    cases step
    exact ⟨state,by rw [Iterator.advance,state]; rfl⟩
  case some =>
    obtain ⟨_,_,step⟩ := unpack step
    cases step
    exact ⟨rfl,rfl⟩
end JsProof.Test262.FunctionOrigin

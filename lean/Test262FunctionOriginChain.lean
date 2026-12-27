import Test262FunctionOriginSyntax

/-!
GetFunctionRealm recurs through bound targets and live proxies.
Function.prototype.bind changes the exposed prototype lookup. An empty
proxy handler leaves that lookup intact. Neither changes the root realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev RealmId := Nat

inductive Link where
  | intrinsic (realm : RealmId) (brand : Brand)
  | allocated (owner : String) (realm : RealmId) (base : Brand)
  deriving Repr, DecidableEq

-- All roles have distinct names. The one actor property is read again
-- through the root reference after every assignment.
inductive Chain where
  | root (name : String) (origin : RealmId)
  | bound (binder : RealmId) (inner : Chain)
  | proxy (provider : RealmId) (inner : Chain)
  deriving Repr

def Chain.name : Chain → String
  | .root x _ => x
  | .bound _ inner | .proxy _ inner => inner.name

def Chain.realm : Chain → RealmId
  | .root _ r => r
  | .bound _ inner | .proxy _ inner => inner.realm

def Chain.wrap (c : Chain) (w : Wrapper) (r : RealmId) : Chain :=
  match w with
  | .bound => .bound r c
  | .proxy => .proxy r c

inductive RealmOf : Chain → RealmId → Prop where
  | direct : RealmOf (.root x r) r
  | viaBound : RealmOf c r → RealmOf (.bound b c) r
  | viaProxy : RealmOf c r → RealmOf (.proxy b c) r

theorem realm_iff {c : Chain} {r} : c.realm = r ↔ RealmOf c r := by
  constructor
  · intro eq
    subst r
    induction c with
    | root => exact .direct
    | proxy _ _ ih => exact .viaProxy ih
    | bound _ _ ih => exact .viaBound ih
  · intro ok
    induction ok with
    | direct => rfl
    | viaBound _ ih | viaProxy _ ih => exact ih

theorem realm_unique {c a b} (first : RealmOf c a) (second : RealmOf c b) :
    a = b := (realm_iff.mpr first).symm.trans (realm_iff.mpr second)

theorem wrapper_origin (c : Chain) (style : Wrapper) (r : RealmId) :
    RealmOf (c.wrap style r) c.realm ∧ (c.wrap style r).name = c.name := by
  cases style <;> exact ⟨realm_iff.mp rfl,rfl⟩

inductive Property where
  | own (id : Link)
  | primitive (value : Datum)
  deriving Repr

def actorPrototype (x : String) (r : RealmId) : Option Literal → Property
  | some v => .primitive v.value
  | none => .own (.allocated x r .object)

def Chain.read (value : Option Literal) : Chain → Property
  | .root x r => actorPrototype x r value
  | .proxy _ c => c.read value
  | .bound _ _ => .primitive .undef

inductive ReadThrough (value : Option Literal) : Chain → Property → Prop where
  | root : ReadThrough value (.root x r) (actorPrototype x r value)
  | proxy : ReadThrough value c p → ReadThrough value (.proxy b c) p
  | bound : ReadThrough value (.bound b c) (.primitive .undef)

theorem read_iff {c : Chain} {value p} : c.read value = p ↔ ReadThrough value c p := by
  constructor
  · intro eq
    subst p
    induction c with
    | root => exact .root
    | proxy _ _ ih => exact .proxy ih
    | bound => exact .bound
  · intro ok
    induction ok with
    | root | bound => rfl
    | proxy _ ih => exact ih

def Chain.choose (c : Chain) (v : Option Literal) (base : Brand) : Link :=
  match c.read v with
  | .own id => id
  | .primitive _ => .intrinsic c.realm base

inductive Select (c : Chain) (v : Option Literal) (base : Brand) : Link → Prop where
  | own {id : Link} : ReadThrough v c (.own id) → Select c v base id
  | fallback : ReadThrough v c (.primitive d) → RealmOf c r → Select c v base (.intrinsic r base)

theorem select_iff {c : Chain} {v base selected} :
    c.choose v base = selected ↔ Select c v base selected := by
  constructor
  · intro eq
    subst selected
    rw [Chain.choose]
    cases field : c.read v with
    | own => exact .own (read_iff.mp field)
    | primitive => exact .fallback (read_iff.mp field) (realm_iff.mp rfl)
  · intro ok
    cases ok with
    | own found => rw [Chain.choose, read_iff.mpr found]
    | fallback found root => rw [Chain.choose, read_iff.mpr found, realm_iff.mpr root]

theorem recursive_fallback (c : Chain) (v : Literal) (b : Brand) :
    c.choose (some v) b = .intrinsic c.realm b := by
  induction c with
  | root | bound => rfl
  | proxy _ _ ih => exact ih

theorem bound_default (c : Chain) (binder : RealmId) (v : Option Literal) (b : Brand) :
    (Chain.bound binder c).choose v b = .intrinsic c.realm b := rfl

theorem proxy_forwards (c : Chain) (provider : RealmId) (v : Option Literal) (b : Brand) :
    (Chain.proxy provider c).choose v b = c.choose v b := rfl
end JsProof.Test262.FunctionOrigin

import Test262SpeciesEdit
import Test262Globals

/-! ECMA-262 (2025) §§19.2.4–5 and 21.1.2.12–13.
The Number members parseFloat and parseInt initially reference the same
intrinsics as the corresponding globals. Both have [[Call]] and lack
[[Construct]]. The helper uses a separate ordinary function as the target
of Reflect.construct and the queried intrinsic as its newTarget. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesProbes
open Objects

abbrev Realm := SpeciesScripts.Realm
abbrev State := SpeciesScripts.State
abbrev V := Objects.Value

inductive Native where
  | integer
  | decimal
  deriving Lean.ToExpr, Repr, DecidableEq

def Native.name : Native → String
  | .integer => "parseInt"
  | .decimal => "parseFloat"

def Native.arity : Native → Nat
  | .integer => 2
  | .decimal => 1

def Native.key (n : Native) : Key := .string (Assignments.ascii n.name)
def Native.method (n : Native) : Properties.Method := ⟨["Number"],n.name,n.name,n.arity⟩

theorem standard (n : Native) :
    Properties.intrinsicArity n.name = some n.arity ∧
    Constructors.Binds (Properties.standard "Number") ["Number",n.name] n.method := by
  cases n <;> exact ⟨rfl,rfl⟩

structure Reference where
  native : Native
  member : Bool
  deriving Lean.ToExpr, Repr

def Reference.resolve (h : Realm) (r : Reference) : Option ObjectId := do
  if !r.member then return ← SpeciesScripts.objectNamed h r.native.name
  let id ← SpeciesScripts.objectNamed h "Number"
  let o ← h.node id
  let some (.data (.object fn) ..) := o.own r.native.key | none
  return fn

def install (h : Realm) (n : Native) : ObjectId × Realm :=
  let (id,t) := h.allocate (SpeciesScripts.routine ArrayScripts.functionProto n.arity)
  let u := {t with extra := {t.extra with methods := (id,⟨true,false⟩) :: t.extra.methods}}
  (id,SpeciesScripts.put u n.name (.object id))

def initial : Realm :=
  let (int,t) := install SpeciesScripts.initial .integer
  let (decimal,u) := install t .decimal
  let owner := (SpeciesScripts.routine ArrayScripts.functionProto 1).put
    Native.integer.key (SpeciesScripts.ctorDescriptor int)
  let (id,v) := u.allocate (owner.put Native.decimal.key (SpeciesScripts.ctorDescriptor decimal))
  let w := {v with extra := {v.extra with methods := (id,⟨true,true⟩) :: v.extra.methods}}
  SpeciesScripts.put w "Number" (.object id)

def Native.id : Native → ObjectId
  | .integer => SpeciesScripts.initial.nodes.length
  | .decimal => SpeciesScripts.initial.nodes.length + 1

theorem distinct : Native.integer.id ≠ Native.decimal.id := by decide

theorem aliases (n : Native) :
    Reference.resolve initial ⟨n,false⟩ = some n.id ∧
    Reference.resolve initial ⟨n,true⟩ = some n.id := by
  cases n <;> exact ⟨rfl,rfl⟩

theorem identity (r : Reference) : r.resolve initial = some r.native.id := by
  obtain ⟨n,global⟩ := r
  cases global
  · exact (aliases n).1
  · exact (aliases n).2

theorem methods (n : Native) :
    SpeciesScripts.callable initial (.object n.id) = true ∧
    (SpeciesScripts.kind initial n.id).constructible = false ∧
    initial.node n.id = some (SpeciesScripts.routine ArrayScripts.functionProto n.arity) := by
  cases n <;> exact ⟨rfl,rfl,rfl⟩

def query (r : Reference) : Option Bool := do
  let id ← r.resolve initial
  guard (SpeciesScripts.callable initial (.object id))
  return (SpeciesScripts.kind initial id).constructible

theorem probe (r : Reference) :
    query r = some false ∧
    ¬ Constructors.Constructible (.method r.native.method) ∧
    Constructors.HelperReturns (.method r.native.method) false := by
  refine ⟨?_,Constructors.method_not_constructor _,Constructors.helper_false _⟩
  rw [query,identity]
  dsimp only [Bind.bind,Option.bind]
  rw [(methods r.native).1,(methods r.native).2.1]
  rfl

theorem probe_exact {r : Reference} {answer : Bool} :
    query r = some answer ↔ Constructors.HelperReturns (.method r.native.method) answer := by
  constructor
  · intro seen
    cases Option.some.inj ((probe r).1.symm.trans seen)
    exact (probe r).2.2
  · intro observed
    rw [Constructors.helper_exact observed]
    exact (probe r).1

end JsProof.Test262.SpeciesProbes

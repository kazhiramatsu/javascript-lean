import Test262ClassShapeSnapshot

/-!
The operational checker and the derivations agree on each observation,
including the resulting state used by the next query.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

def test (h : World) (a b : V) : Option World :=
  if a = b then some h else none

def Scope.observe (s : Scope) (h : World) : Query → Option World
  | .binding x expected => do test h (← s.binding h x) (.primitive (.text expected))
  | .slot name n => do test h (← ObjectBox.lookup h name) (num n)
  | .callable site expected => do
    let (id,k,t) ← s.reference h site
    let (.object fn,u) ← s.read t id k | none
    let _ ← s.find fn
    test u (str "function") (.primitive (.text expected))
  | .access site invoke expected => do
    let (id,k,t) ← s.reference h site
    let (v,u) ← s.getter t id k invoke
    test u v (num expected)
  | .assign site value => do
    let (id,k,t) ← s.reference h site
    s.applySetter t id k (num value)
  | .inspect name => s.inspect h name
  | .own target k b => s.inspectOwn h target k b
  | .throws target k b => s.block h target k b

def Observed (s : Scope) (h : World) : Query → World → Prop
  | .binding x expected,t => s.binding h x = some (.primitive (.text expected)) ∧ h = t
  | .slot name n,t => ObjectBox.lookup h name = some (num n) ∧ h = t
  | .callable site expected,t =>
    ∃ id k u fn reg, Reference s h site id k u ∧ Access s u id k (.object fn) t ∧
      s.find fn = some reg ∧ str "function" = .primitive (.text expected)
  | .access site invoke expected,t =>
    ∃ id k u, Reference s h site id k u ∧ Reads s u id k invoke (num expected) t
  | .assign site value,t =>
    ∃ id k u, Reference s h site id k u ∧ Assigned s u id k (num value) t
  | .inspect name,t => Inspected s h name t
  | .own target k b,t => InspectedOwn s h target k b t
  | .throws target k b,t => Blocked s h target k b t

def run (s : Scope) (h : World) : List Query → Option World
  | [] => some h
  | q::qs => do run s (← s.observe h q) qs

inductive Executed (s : Scope) : World → List Query → World → Prop where
  | done : Executed s h [] h
  | next : Observed s h q t → Executed s t qs z → Executed s h (q::qs) z

variable {s : Scope} {h t : World} {q : Query} {qs : List Query}

theorem test_iff {a b : V} : test h a b = some t ↔ a = b ∧ h = t := by
  unfold test
  split
  · next eq =>
    constructor
    · intro ok;exact ⟨eq,Option.some.inj ok⟩
    · intro ok;exact congrArg some ok.2
  · next ne =>
    constructor
    · intro ok;cases ok
    · intro ok;exact False.elim (ne ok.1)

theorem observe_iff : s.observe h q = some t ↔ Observed s h q t := by
  cases q with
  | binding name expected =>
    constructor
    · intro ok
      obtain ⟨_,first,second⟩ := unpack ok
      obtain ⟨rfl,rfl⟩ := test_iff.mp second
      exact ⟨first,rfl⟩
    · rintro ⟨first,rfl⟩
      exact repack first (test_iff.mpr ⟨rfl,rfl⟩)
  | slot name n =>
    constructor
    · intro ok
      obtain ⟨_,first,second⟩ := unpack ok
      obtain ⟨rfl,rfl⟩ := test_iff.mp second
      exact ⟨first,rfl⟩
    · rintro ⟨first,rfl⟩
      exact repack first (test_iff.mpr ⟨rfl,rfl⟩)
  | callable site expected =>
    constructor
    · intro ok
      obtain ⟨⟨_,_,_⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨v,_⟩,read,ok⟩ := unpack ok
      cases v <;> try cases ok
      obtain ⟨_,entry,done⟩ := unpack ok
      obtain ⟨same,rfl⟩ := test_iff.mp done
      exact ⟨_,_,_,_,_,reference_iff.mp left,read_iff.mp read,entry,same⟩
    · rintro ⟨_,_,_,_,_,left,read,entry,same⟩
      exact repack (reference_iff.mpr left) (repack (read_iff.mpr read)
        (repack entry (test_iff.mpr ⟨same,rfl⟩)))
  | access site invoke expected =>
    constructor
    · intro ok
      obtain ⟨⟨_,_,_⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,read,done⟩ := unpack ok
      obtain ⟨rfl,rfl⟩ := test_iff.mp done
      exact ⟨_,_,_,reference_iff.mp left,reads_iff.mp read⟩
    · rintro ⟨_,_,_,left,read⟩
      exact repack (reference_iff.mpr left) (repack (reads_iff.mpr read)
        (test_iff.mpr ⟨rfl,rfl⟩))
  | assign site value =>
    constructor
    · intro ok
      obtain ⟨⟨_,_,_⟩,left,set⟩ := unpack ok
      exact ⟨_,_,_,reference_iff.mp left,setter_iff.mp set⟩
    · rintro ⟨_,_,_,left,set⟩
      exact repack (reference_iff.mpr left) (setter_iff.mpr set)
  | inspect => exact inspect_iff
  | own => exact inspect_own_iff
  | throws => exact block_iff

theorem executed_iff : run s h qs = some t ↔ Executed s h qs t := by
  constructor
  · induction qs generalizing h with
    | nil => intro ok;cases ok;exact .done
    | cons q qs ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (observe_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => exact repack (observe_iff.mpr first) ih
end JsProof.Test262.ClassShape

import Test262DescriptorFactoryInstall

/-! A descriptor object is consumed directly, or through one ordinary
own field of a new bag. On the latter path collect all descriptors
before committing any definition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFactory
open Objects
open DescriptorScripts (Store State V guard_then)
open Values (Text)

structure Request where
  many : Bool
  target : String
  key : Text
  attributes : String
  deriving Repr, Lean.ToExpr

def bag (h : Store) (key : Key) (src : ObjectId) :=
  h.allocate (DescriptorScripts.normalObject.put key (.fresh (.object src)))

def choose (fs : Functions) (h : Store) (i : ObjectId) (key : Key) (src : ObjectId) :
    Bool → Option Store
  | false => single fs h i key src
  | true => do
    let (j,u) := bag h key src
    let (.normal (.object n),s) ← Objects.Properties.defineProperties (hooks fs) u
      u.nodes.length i j | none
    guard (n == i && !s.extra.invalid)
    return s

def Chosen (fs : Functions) (h : Store) (i : ObjectId) (key : Key) (src : ObjectId) :
    Bool → Store → Prop
  | false,s => Single fs h i key src s
  | true,s =>
    let (j,u) := bag h key src
    s.extra.invalid = false ∧
      Objects.Properties.DefinesMany (hooks fs) u u.nodes.length i j (.normal (.object i),s)

def transfer (w : World) (r : Request) : Option World := do
  let i ← object w.heap r.target
  let j ← object w.heap r.attributes
  return { w with heap := ← choose w.factories w.heap i (.string r.key) j r.many }

def Transfer (w : World) (r : Request) (z : World) : Prop :=
  z.factories = w.factories ∧ ∃ i j,
    object w.heap r.target = some i ∧ object w.heap r.attributes = some j ∧
    Chosen w.factories w.heap i (.string r.key) j r.many z.heap

theorem choose_iff {fs h i key src many t} :
    choose fs h i key src many = some t ↔ Chosen fs h i key src many t := by
  cases many with
  | false => exact single_iff
  | true =>
    rw [choose,Chosen]
    generalize bag h key src = pair
    obtain ⟨j,u⟩ := pair
    constructor
    · intro yes
      obtain ⟨⟨r,s⟩,done,ok⟩ := Assign.bind_some_iff.mp yes
      cases r with
      | typeError | throwValue => cases ok
      | normal v =>
        cases v with
        | primitive | symbol => cases ok
        | object n =>
          obtain ⟨valid,eq⟩ := guard_then.mp ok
          cases eq
          obtain ⟨same,clean⟩ := Bool.and_eq_true_iff.mp valid
          cases Nat.eq_of_beq_eq_true same
          exact ⟨(Bool.not_eq_true' _).mp clean,Objects.Properties.defineProperties_iff.mp done⟩
    · rintro ⟨clean,done⟩
      apply Assign.bind_some_iff.mpr
      refine ⟨_,Objects.Properties.defineProperties_iff.mpr done,?_⟩
      exact guard_then.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _,(Bool.not_eq_true' _).mpr clean⟩,rfl⟩

theorem transfer_iff {w r z} : transfer w r = some z ↔ Transfer w r z := by
  unfold transfer
  constructor
  · intro ok
    obtain ⟨i,hit,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,read,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨s,step,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨rfl,i,j,hit,read,choose_iff.mp step⟩
  · rintro ⟨same,i,j,hit,read,step⟩
    refine Assign.bind_some_iff.mpr ⟨_,hit,Assign.bind_some_iff.mpr ⟨_,read,
      Assign.bind_some_iff.mpr ⟨_,choose_iff.mpr step,?_⟩⟩⟩
    rw [← same];rfl

end JsProof.Test262.DescriptorFactory

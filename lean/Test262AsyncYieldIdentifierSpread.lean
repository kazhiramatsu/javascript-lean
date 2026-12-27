import ObjectCopyData
import Test262ObjectValues

/-!
Data spreads at distinct resumptions of a generator. All overwrite and key-order laws below quantify over arbitrary values in the ten source descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open Objects
open GeneratorMeta (key V Store)

def sym : Key := .symbol 0

/-- Four distinct freshly allocated data objects are visible to the
spread evaluation. The inner function allocates one more. No reference
is shared with the observer until the outer object has been produced. -/
structure Sources where
  x : V
  a₁ : V
  b₁ : V
  s₁ : V
  y : V
  a₂ : V
  b₂ : V
  s₂ : V
  z : V
  b₃ : V

def Sources.first (p : Sources) : Object :=
  {properties := [(key "x",.fresh p.x),(key "a",.fresh p.a₁),
    (key "b",.fresh p.b₁),(sym,.fresh p.s₁)]}

def Sources.second (p : Sources) : Object :=
  {properties := [(key "y",.fresh p.y),(key "a",.fresh p.a₂),
    (key "b",.fresh p.b₂),(sym,.fresh p.s₂)]}

def Sources.last (p : Sources) : Object :=
  {properties := [(key "z",.fresh p.z),(key "b",.fresh p.b₃)]}

/-- Reserve disjoint slots for values supplied by later next calls.
They are data literals and cannot inspect or alter any earlier slot. -/
def Sources.store (p : Sources) (target inner : Object := {}) : Store :=
  ⟨[target,inner,p.first,p.second,p.last],()⟩

def Sources.interim (p : Sources) : Object :=
  {properties := [(key "x",.fresh p.x),(key "a",.fresh p.a₂),
    (key "b",.fresh p.b₂),(sym,.fresh p.s₂),(key "y",.fresh p.y)]}

def Sources.result (p : Sources) : Object :=
  {properties := [(key "x",.fresh p.x),(key "a",.fresh p.a₂),
    (key "b",.fresh p.b₃),(sym,.fresh p.s₂),(key "y",.fresh p.y),(key "z",.fresh p.z)]}

def ops : Assign.Ops Unit := Assign.ordinary (fun _ _ _ h => (.throwValue .undef,h))

def spread (h : Store) (destination source : Nat) : Option Store := do
  let t ← Copy.run ops h destination (.object source) []
  let .normal () := t.result | none
  return t.heap

def Spreads (h : Store) (destination source : Nat) (next : Store) : Prop :=
  ∃ t, Copy.Copies ops h destination (.object source) [] t ∧
    t.result = .normal () ∧ t.heap = next

theorem spreads_iff {h out : Store} {i j : Nat} :
    spread h i j = some out ↔ Spreads h i j out := by
  constructor
  · intro r
    unfold spread at r
    cases hr : Copy.run ops h i (.object j) [] with
    | none => rw [hr] at r; contradiction
    | some t =>
      rw [hr] at r
      cases t with
      | mk result heap events =>
        cases result with
        | normal => exact ⟨_,Copy.copies_iff.mp hr,rfl,Option.some.inj r⟩
        | _ => contradiction
  · rintro ⟨⟨r,k,l⟩,pr,eq,rfl⟩
    cases eq
    unfold spread
    rw [Copy.copies_iff.mpr pr]
    rfl

/-- The nested function has its own var environment. Its parameter
and local named yield refer to the same source at the return site. -/
def localCopy (h : Store) (arg : Nat) : Option Store := do
  let localYield := arg
  let h ← spread h 1 localYield
  spread h 0 1

def enumerableStrings (o : Object) : List Key :=
  o.ownKeys.filter fun k =>
    match k with
    | .symbol _ => false
    | .string _ => ((o.own k).map Descriptor.enumerable).getD false

set_option maxHeartbeats 1200000 in
theorem exact_copies (p : Sources) :
    spread p.store 0 2 = some (p.store p.first) ∧
    spread (p.store p.first) 1 3 = some (p.store p.first p.second) ∧
    spread (p.store p.first p.second) 0 1 = some (p.store p.interim p.second) ∧
    spread (p.store p.interim p.second) 0 4 = some (p.store p.result p.second) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem overrides (p : Sources) :
    localCopy (p.store p.first) 3 = some (p.store p.interim p.second) ∧
    p.result.ownKeys = [key "x",key "a",key "b",key "y",key "z",sym] ∧
    enumerableStrings p.result = [key "x",key "a",key "b",key "y",key "z"] ∧
    p.result.own (key "a") = some (.fresh p.a₂) ∧
    p.result.own (key "b") = some (.fresh p.b₃) ∧
    p.result.own sym = some (.fresh p.s₂) := by
  obtain ⟨_,h₂,h₃,_⟩ := exact_copies p
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold localCopy
  dsimp only
  rw [h₂]
  exact h₃

end JsProof.Test262.AsyncYieldIdentifier

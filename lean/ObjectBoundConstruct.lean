import ObjectBoundForward
import ObjectClassConstructor

/-! ECMA-262 2025 §§10.2.2, 10.4.1.2 and 10.4.1.3. Creation copies
constructibility from the target. A bound construction forwards
arguments, substitutes the new target only on exact identity and
ignores the receiver captured by bind. A nonconstructor is rejected
by the surrounding new expression before [[Construct]] is called. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundForward
open ClassDefinition (Callable Constructible)

variable {S : Type}
abbrev Build (S : Type) := Heap S → ObjectId → List Value → ObjectId → Option (Outcome S ObjectId)

def redirected (wrapper target newTarget : ObjectId) :=
  if newTarget = wrapper then target else newTarget

def Binding.construct (b : Binding) (wrapper : ObjectId) (kind : Callable)
    (create : Build S) (h : Heap S) (args : List Value) (newTarget : ObjectId) :
    Option (Outcome S ObjectId) :=
  if (Callable.bound kind).constructor then
    create h b.target (b.args ++ args) (redirected wrapper b.target newTarget)
  else some (.typeError,h)

theorem self (b : Binding) (id : ObjectId) (kind : Callable) (ok : Constructible kind)
    (create : Build S) (h : Heap S) (tail : List Value) :
    b.construct id kind create h tail id = create h b.target (b.args ++ tail) b.target := by
  rw [Binding.construct,ClassDefinition.constructor_iff.mpr (.bound ok),redirected,ite_eq_left (Eq.refl id)]
  rfl

theorem foreign (b : Binding) (kind : Callable) (ok : Constructible kind)
    (create : Build S) (h : Heap S) (tail : List Value) {id n : ObjectId} (different : n ≠ id) :
    b.construct id kind create h tail n = create h b.target (b.args ++ tail) n := by
  rw [Binding.construct,ClassDefinition.constructor_iff.mpr (.bound ok),redirected,
    ite_eq_right different];rfl

theorem ignores_bound_this (b : Binding) (id : ObjectId) (kind : Callable) (other : Value)
    (create : Build S) (h : Heap S) (tail : List Value) (n : ObjectId) :
    ({ b with receiver := other } : Binding).construct id kind create h tail n =
      b.construct id kind create h tail n := rfl

theorem blocked (b : Binding) (id : ObjectId) (kind : Callable) (no : ¬ Constructible kind)
    (create : Build S) (h : Heap S) (tail : List Value) (n : ObjectId) :
    b.construct id kind create h tail n = some (.typeError,h) := by
  have reject := fun yes => no (ClassDefinition.bound_iff.mp
    (ClassDefinition.constructor_iff.mp yes))
  rw [Binding.construct,ite_eq_right reject]

theorem returned_iff {b : Binding} {id n i : ObjectId} {kind : Callable}
    {create : Build S} {h t : Heap S} {tail : List Value} :
    b.construct id kind create h tail n = some (.normal i,t) ↔
      Constructible kind ∧
      create h b.target (b.args ++ tail) (redirected id b.target n) = some (.normal i,t) := by
  rw [Binding.construct]
  cases possible : (Callable.bound kind).constructor with
  | true => exact ⟨fun ok => ⟨ClassDefinition.bound_iff.mp
        (ClassDefinition.constructor_iff.mp possible),ok⟩,fun ok => ok.2⟩
  | false =>
    constructor
    · intro bad;cases bad
    · rintro ⟨yes,_⟩
      rw [ClassDefinition.constructor_iff.mpr (.bound yes)] at possible;cases possible

-- The target here is an ordinary base constructor. A derived class
-- has a distinct return protocol and is outside this rule.
def baseResult (fresh : ObjectId) : Value → ObjectId
  | .object i => i
  | _ => fresh

theorem explicit_object (fresh answer : ObjectId) : baseResult fresh (.object answer) = answer := rfl

theorem ordinary_result (fresh : ObjectId) (v : Value)
    (no : ∀ i, v ≠ .object i) : baseResult fresh v = fresh := by
  cases v with
  | object i => exact False.elim (no i rfl)
  | _ => rfl

end JsProof.Objects.BoundForward

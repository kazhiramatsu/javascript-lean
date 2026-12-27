import ObjectClassHeritage

/-!
IsConstructor on a closed subset of function kinds. BoundFunctionCreate
and ProxyCreate both copy the target's construction capability. This
rule is independent of whether Get would find a prototype property.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

inductive Kind where
  | arrow | asyncArrow | asyncFn | generator | asyncGenerator | method
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Callable where
  | ordinary | builtinProxy
  | nonConstructor (kind : Kind)
  | bound (target : Callable)
  | proxy (target : Callable)
  deriving Repr, Lean.ToExpr

inductive Constructible : Callable → Prop where
  | ordinary : Constructible .ordinary
  | builtin : Constructible .builtinProxy
  | bound : Constructible target → Constructible (.bound target)
  | proxy : Constructible target → Constructible (.proxy target)

def Callable.constructor : Callable → Bool
  | .ordinary | .builtinProxy => true
  | .nonConstructor _ => false
  | .bound f | .proxy f => f.constructor

variable {f : Callable}

theorem constructor_iff : f.constructor = true ↔ Constructible f := by
  induction f with
  | ordinary => exact ⟨fun _ => .ordinary,fun _ => rfl⟩
  | builtinProxy => exact ⟨fun _ => .builtin,fun _ => rfl⟩
  | nonConstructor _ => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | bound _ ih =>
    constructor
    · intro ok;exact .bound (ih.mp ok)
    · intro ok;cases ok with | bound parent => exact ih.mpr parent
  | proxy _ ih =>
    constructor
    · intro ok;exact .proxy (ih.mp ok)
    · intro ok;cases ok with | proxy parent => exact ih.mpr parent

theorem bound_iff : Constructible (.bound f) ↔ Constructible f := by
  rw [← constructor_iff,← constructor_iff];rfl

theorem proxy_iff : Constructible (.proxy f) ↔ Constructible f := by
  rw [← constructor_iff,← constructor_iff];rfl

theorem not_constructor (k : Kind) : ¬Constructible (.nonConstructor k) := by
  intro bad;cases bad

variable {S : Type}
abbrev Reader (S : Type) := Heap S → ObjectId → Option (Outcome S Value)

def Callable.ops (f : Callable) (id functionProto : ObjectId) (read : Reader S) : Heritage S :=
  ⟨functionProto,fun i => decide (i = id) && f.constructor,read⟩

theorem gate_exact (id proto : ObjectId) (read : Reader S) :
    (f.ops id proto read).constructor id = true ↔ Constructible f := by
  change (decide (id = id) && f.constructor) = true ↔ _
  rw [decide_eq_true rfl]; exact constructor_iff

theorem no_get (no : ¬ Constructible f) (id proto : ObjectId) (read : Reader S) (h : Heap S) :
    select (f.ops id proto read) h (.object id) = some (.typeError,h) := by
  apply skipped
  cases accepted : (f.ops id proto read).constructor id with
  | false => rfl
  | true => exact False.elim (no ((gate_exact id proto read).mp accepted))

theorem nonconstructor_family (k : Kind) (id proto : ObjectId) (read : Reader S) (h : Heap S) :
    let target := Callable.nonConstructor k
    select (target.ops id proto read) h (.object id) = some (.typeError,h) ∧
    select ((Callable.bound target).ops id proto read) h (.object id) = some (.typeError,h) ∧
    select ((Callable.proxy target).ops id proto read) h (.object id) = some (.typeError,h) :=
  ⟨no_get (not_constructor k) _ _ _ _,
   no_get (fun c => not_constructor k (bound_iff.mp c)) _ _ _ _,
   no_get (fun c => not_constructor k (proxy_iff.mp c)) _ _ _ _⟩

end JsProof.Objects.ClassDefinition

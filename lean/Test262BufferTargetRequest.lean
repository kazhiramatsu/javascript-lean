import Test262BufferBuild
import Test262Reflexivity
import Test262CompoundNumbers
import ObjectDefineOwn

/-!
The Reflect.construct input array, rather than adjacent local declarations, determines
what reaches the constructor. Check bound prototype definitions and writable ordinary
function prototype assignments against the shared object semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferTarget
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


def large : Nat := 7 * 1125899906842624

theorem seven_pib :
    Compound.ArithmeticNumber.product (.ofNat 7) (.ofNat 1125899906842624) =
      some (.ofNat large) := by kernel_rfl

theorem valid_size : DataViews.toIndex (.ofNat large) = .ok large :=
  DataViews.index_natural (by decide)

inductive Arguments where
  | single (n : Nat)
  | fields (length limit : Nat)
  | unused (localLength localLimit : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Arguments.arity : Arguments → Nat
  | .single _ => 1
  | .fields .. => 2
  | .unused .. => 0

def args (shared : Bool) (t : Target) : Arguments → Build.Request
  | .single n => ⟨shared,t,.primitive (.number (.ofNat n)),.omitted⟩
  | .fields n m => ⟨shared,t,.primitive (.number (.ofNat n)),
      .field (.primitive (.number (.ofNat m)))⟩
  | .unused .. => ⟨shared,t,.primitive .undef,.omitted⟩

def withOld (r : Build.Request) (old : Objects.Value) :=
  setup {r with target := .primitive old}

def descriptor (r : Build.Request) : Object :=
  {properties := [(protoKey,r.target.desc)]}

def setter (r : Build.Request) (v : Objects.Value) : Prop :=
  ∀ old, Set (getter r) (withOld r old) 3 protoKey v (.object 3) 1 (.normal true,setup r)

def defines (r : Build.Request) : Prop :=
  Objects.Properties.Applied {} protoKey {getter := some (some 8)} (descriptor r)

theorem assignment {r v} (choice : Build.Request.target r = .primitive v) : setter r v := by
  intro old
  obtain ⟨shared,t,len,opts⟩ := r
  change t = _ at choice
  subst t
  exact set_iff.mpr rfl

theorem installed {r : Build.Request} (tag : r.target = .returnsArray ∨
    r.target = .throwsTest ∨ r.target = .throwsDummy) : defines r := by
  apply Objects.Properties.define_iff.mp
  unfold descriptor
  rcases tag with eq|eq|eq <;> rw [eq] <;> rfl

inductive Prepared (r : Build.Request) : Prop where
  | data : r.target = .object → Prepared r
  | assignment : r.target = .primitive v → setter r v → Prepared r
  | accessor : (r.target = .returnsArray ∨ r.target = .throwsTest ∨ r.target = .throwsDummy) →
      defines r → Prepared r

def valid : Target → Bool
  | .object | .returnsArray | .throwsTest | .throwsDummy | .primitive _ => true
  | _ => false

theorem prepared_iff (r : Build.Request) : valid r.target = true ↔ Prepared r := by
  constructor
  · intro ok
    cases eq : r.target with
    | absent | intrinsic => rw [eq] at ok;cases ok
    | object => exact .data eq
    | primitive v => exact .assignment eq (assignment eq)
    | returnsArray => exact .accessor (.inl eq) (installed (.inl eq))
    | throwsTest => exact .accessor (.inr (.inl eq)) (installed (.inr (.inl eq)))
    | throwsDummy => exact .accessor (.inr (.inr eq)) (installed (.inr (.inr eq)))
  · intro ready
    cases ready with
    | data eq | assignment eq _ => rw [eq];rfl
    | accessor eq _ => rcases eq with eq|eq|eq <;> rw [eq] <;> rfl

theorem empty_args (s : Bool) (n m : Nat) :
    args s .throwsDummy (.unused n m) = ⟨s,.throwsDummy,.primitive .undef,.omitted⟩ ∧
    Arguments.arity (.unused n m) = 0 := ⟨rfl,rfl⟩

end JsProof.Test262.BufferTarget

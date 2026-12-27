import ObjectCompound

/-!
Conditional Number exponentiation, ECMA-262 (2025) §§4.4.1 and
6.1.6.1.3 step 13. This lemma separates the exact numerical target,
the engine assumption and the assignment effects. No executable
source profile is extended.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Compound.Power
open Values

def represents (n : Nat) : Prop :=
  (Number.ofNat n).finiteUnits = some (false,n * 2^1074)

def Inputs (x n : Nat) : Prop :=
  represents x ∧ represents n ∧ represents (x^n)

abbrev Engine := Number → Number → Number

def ExactAt (engine : Engine) (x n : Nat) : Prop :=
  engine (.ofNat x) (.ofNat n) = Number.ofNat (x^n)

variable {S L R : Type}

def withEngine (a : Actions S L R) (engine : Engine) : Actions S L R :=
  { a with apply := fun h op old rhs =>
      match op, old, rhs with
      | .exp, .primitive (.number x), .primitive (.number y) =>
        some (Objects.Completion.normal (Value.primitive (.number (engine x y))),h)
      | _,_,_ => a.apply h op old rhs }

def number (x : Nat) : Value := .primitive (.number (Number.ofNat x))

/-- The exponentiation result is the mathematical target exactly when
    the engine gives that value and the reference accepts the write.
    Resolve, GetValue and the RHS have independent intermediate heaps. -/
theorem exact_iff {a : Actions S L R} {x n : Nat} {left : L} {ref : R}
    {h t u v w : Heap S} (engine : Engine)
    (resolved : a.resolve h = some (.normal left,t))
    (read : a.read t left = some (.normal (ref,number x),u))
    (rhs : a.rhs u none = some (.normal (number n),v)) :
    (Inputs x n ∧ Executes (withEngine a engine) (.binary .exp) h (.normal (number (x^n)),w)) ↔
    (Inputs x n ∧ ExactAt engine x n ∧ a.write v ref (number (x^n)) = some (.normal (),w)) := by
  constructor
  · rintro ⟨safe,ok⟩
    obtain ⟨_,_,_,_,_,_,_,_,start,got,arg,op,put⟩ := binary_success ok
    cases Option.some.inj (resolved.symm.trans start)
    cases Option.some.inj (read.symm.trans got)
    cases Option.some.inj (rhs.symm.trans arg)
    have result : some (Objects.Completion.normal (Value.primitive (.number (engine (.ofNat x) (.ofNat n)))),v) =
        some (Objects.Completion.normal (number (x^n)),_) := op
    have eq := Option.some.inj result
    have fixed := Datum.number.inj (Value.primitive.inj
      (Objects.Completion.normal.inj (congrArg Prod.fst eq)))
    cases congrArg Prod.snd eq
    exact ⟨safe,fixed,put⟩
  · rintro ⟨safe,exactAt,put⟩
    refine ⟨safe,.normal resolved (.normal read (.eval rfl (.normal rhs ?_)))⟩
    have applied : (withEngine a engine).apply v .exp (number x) (number n) =
        some (.normal (number (x^n)),v) := by
      change some (Objects.Completion.normal (Value.primitive (.number (engine _ _))),v) = _
      unfold ExactAt at exactAt
      rw [exactAt]; rfl
    exact .normal applied (.normal put rfl)

end JsProof.Objects.Compound.Power

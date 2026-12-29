import ObjectBoundConstruct

/-! ECMA-262 (2025) §10.4.1.2. A fresh chain of bound function
objects has consecutive identities. A request directed at an inner
wrapper changes newTarget at that wrapper, even if the first call
preserved the supplied identity. Each bind can have its own argument
list and receiver. No restrictions are placed on the base constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundForward.Chain
open ClassDefinition (Callable Constructible)

def kind : Nat → Callable
  | 0 => .ordinary
  | n+1 => .bound (kind n)

theorem constructor (n : Nat) : Constructible (kind n) := by
  induction n with
  | zero => exact .ordinary
  | succ _ ih => exact .bound ih

structure Capture where
  receiver : Value
  args : List Value

abbrev Links := Nat → Capture

def binding (base : ObjectId) (links : Links) (d : Nat) : Binding :=
  ⟨base+d,(links d).receiver,(links d).args⟩

def prepend (links : Links) : Nat → List Value → List Value
  | 0,tail => tail
  | n+1,tail => prepend links n ((links n).args ++ tail)

variable {S : Type}

def invoke (base : ObjectId) (links : Links) (build : Build S) :
    Nat → Heap S → List Value → ObjectId → Option (Outcome S ObjectId)
  | 0,h,args,nt => build h base args nt
  | d+1,h,args,nt => (binding base links d).construct (base+(d+1)) (kind d)
      (fun state _ vs n => invoke base links build d state vs n) h args nt

variable (base : ObjectId) (links : Links) (build : Build S)
  (h : Heap S) (args : List Value) {k d : Nat}

theorem relative (within : k ≤ d) :
    invoke base links build d h args (base+k) =
      build h base (prepend links d args) base := by
  induction d generalizing k args with
  | zero =>
    cases Nat.eq_zero_of_le_zero within
    rfl
  | succ d ih =>
    rw [invoke,prepend]
    rcases Nat.eq_or_lt_of_le within with same | earlier
    · rw [same,BoundForward.self _ _ _ (constructor d)]
      exact ih _ (Nat.le_refl d)
    · rw [BoundForward.foreign _ _ (constructor d) _ _ _ (Nat.ne_of_lt
        (Nat.add_lt_add_left earlier base))]
      exact ih _ (Nat.le_of_lt_succ earlier)

theorem outside {nt : ObjectId} (foreignId : nt < base ∨ base+d < nt) :
    invoke base links build d h args nt = build h base (prepend links d args) nt := by
  induction d generalizing args with
  | zero => rfl
  | succ d ih =>
    have diff : nt ≠ base+(d+1) := by
      rcases foreignId with before | later
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le before (Nat.le_add_right _ _))
      · exact Nat.ne_of_gt later
    rw [invoke,prepend,BoundForward.foreign _ _ (constructor d) _ _ _ diff]
    apply ih
    exact foreignId.imp_right (fun lt => Nat.lt_trans (Nat.lt_succ_self _) lt)

def empty : Links := fun _ => ⟨.undef,[]⟩

theorem no_arguments (d : Nat) : prepend empty d args = args := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih

theorem route :
    invoke base empty build d h args (base+k) =
      build h base args (if k ≤ d then base else base+k) := by
  by_cases within : k ≤ d
  · rw [relative base empty build h args within,no_arguments,ite_eq_left within]
  · rw [outside base empty build h args
      (.inr (Nat.add_lt_add_left (Nat.lt_of_not_ge within) base)),no_arguments,ite_eq_right within]

end JsProof.Objects.BoundForward.Chain

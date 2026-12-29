import Test262HTMLDDAOperatorsState

/-! Operand reads are separated from conversion. typeof only accepts
resolved values here. An unresolved name in an unselected arm of a
conditional or logical operator never needs to be read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAOperators
open Objects TopLevel
open GeneratorMeta (V flag guarded)

inductive Unary where
  | plain | typeName | not | doubleNot
  deriving Repr, Lean.ToExpr

def applyUnary (v : V) : Unary → V
  | .plain => v
  | .typeName => typeOf v
  | .not => flag (!HTMLDDA.truth slot v)
  | .doubleNot => flag (HTMLDDA.truth slot v)

structure Operand where
  op : Unary
  arg : Atom
  deriving Repr, Lean.ToExpr

def load (g : Env) (x : Operand) : Option V := do
  return applyUnary (← read g x.arg) x.op

def Loaded (g : Env) (x : Operand) (v : V) :=
  ∃ a, Read g x.arg a ∧ v = applyUnary a x.op

theorem loaded {g x v} (ok : load g x = some v) : Loaded g x v := by
  unfold load at ok
  obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨_,resolved hit,rfl⟩

inductive Equality where
  | strict | loose
  deriving Repr, Lean.ToExpr

def applyEquality (x y : V) : Equality → Option Bool
  | .strict => some (HTMLDDA.strict x y)
  | .loose => HTMLDDA.loose slot x y

def polarity (neg test : Bool) := flag (if neg then !test else test)

abbrev Arms := List (Atom × Atom)

def selectCase (g : Env) (x : V) : Arms → Option V
  | [] => some .undef
  | (a,b)::rest => do
    let y ← read g a
    if HTMLDDA.strict x y then read g b else selectCase g x rest

inductive Selected (g : Env) (x : V) : Arms → V → Prop where
  | missing : Selected g x [] .undef
  | take : Read g a y → HTMLDDA.strict x y = true → Read g b v → Selected g x ((a,b)::cs) v
  | skip : Read g a y → HTMLDDA.strict x y = false → Selected g x cs v →
      Selected g x ((a,b)::cs) v

theorem selected {g x cs v} (ok : selectCase g x cs = some v) : Selected g x cs v := by
  induction cs with
  | nil => cases ok; exact .missing
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    rw [selectCase] at ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => exact .take (resolved hit) yes (resolved rest)
    next no => exact .skip (resolved hit) (Bool.eq_false_iff.mpr no) (ih rest)

inductive Pure where
  | single (a : Operand)
  | equal (e : Equality) (neg : Bool) (a b : Operand)
  | same (a b : Atom)
  | conditional (test : Operand) (yes no : Atom)
  | switchOn (x : Atom) (cs : Arms)
  deriving Repr, Lean.ToExpr

def pureValue (g : Env) : Pure → Option V
  | .single a => load g a
  | .equal e neg a b => do
    let x ← load g a
    let y ← load g b
    return polarity neg (← applyEquality x y e)
  | .same a b => do
    let fn ← publication g true
    guard (decide (fn = .object sameId))
    let x ← read g a
    let y ← read g b
    return flag (Identity.same x y)
  | .conditional test yes no => do
    if HTMLDDA.truth slot (← load g test) then read g yes else read g no
  | .switchOn x cs => do selectCase g (← read g x) cs

inductive PureValue (g : Env) : Pure → V → Prop where
  | single : Loaded g a v → PureValue g (.single a) v
  | equal : Loaded g a x → Loaded g b y → applyEquality x y e = some test →
      PureValue g (.equal e neg a b) (polarity neg test)
  | same : Published g true (.object sameId) → Read g a x → Read g b y →
      PureValue g (.same a b) (flag (Identity.same x y))
  | yes : Loaded g test x → HTMLDDA.truth slot x = true → Read g a v →
      PureValue g (.conditional test a b) v
  | no : Loaded g test x → HTMLDDA.truth slot x = false → Read g b v →
      PureValue g (.conditional test a b) v
  | switchOn : Read g x v → Selected g v cs w → PureValue g (.switchOn x cs) w

theorem computed {g p v} (ok : pureValue g p = some v) : PureValue g p v := by
  cases p <;> unfold pureValue at ok
  · exact .single (loaded ok)
  · obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,test,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .equal (loaded left) (loaded right) test
  · obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
    have same := of_decide_eq_true (guarded right)
    obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,right,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    rw [same] at method
    exact .same (published method) (resolved left) (resolved right)
  · obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => exact .yes (loaded test) yes (resolved rest)
    next no => exact .no (loaded test) (Bool.eq_false_iff.mpr no) (resolved rest)
  · obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
    exact .switchOn (resolved test) (selected rest)

end JsProof.Test262.HTMLDDAOperators

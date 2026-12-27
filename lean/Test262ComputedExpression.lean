import Test262ComputedFunction

/-!
Evaluation for the nonnegative int32 subset, with a persistent primitive
local. Every successful arithmetic step has an exact binary64 interpretation.
Short-circuiting can skip the entire right operand, including its lookup.
No integer truncation stands in for fractional division or underflow.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

set_option exponentiation.threshold 4096

/-- Unfold one nonnegative bit at a time using structural recursion. -/
def lowOr (a b : Nat) : Nat := if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0

private theorem low_lt (a b : Nat) : lowOr a b < 2 := by
  unfold lowOr; split <;> decide

def orBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => lowOr a b + 2 * orBits n (a / 2) (b / 2)

def bitAt : Nat → Nat → Nat
  | 0, n => n % 2
  | i+1, n => bitAt i (n / 2)

theorem orBits_spec {i width : Nat} (lt : i < width) (a b : Nat) :
    bitAt i (orBits width a b) = 1 ↔ bitAt i a = 1 ∨ bitAt i b = 1 := by
  induction width generalizing i a b with
  | zero => cases lt
  | succ n ih =>
    cases i with
    | zero =>
      rw [bitAt,orBits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low_lt a b),
        bitAt,bitAt,lowOr]
      split
      · rename_i h; exact iff_of_true rfl h
      · rename_i h; exact iff_of_false (by decide) h
    | succ k =>
      rw [bitAt,bitAt,bitAt,orBits,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (low_lt a b),Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ lt) _ _

theorem orBits_range (width a b : Nat) : orBits width a b < 2^width := by
  induction width generalizing a b with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    let q := orBits n (a/2) (b/2)
    have bound : q+1 ≤ 2^n := Nat.succ_le_of_lt (ih _ _)
    rw [orBits,Nat.pow_succ,Nat.mul_comm (2^n) 2]
    calc
      lowOr a b + 2*q < 2 + 2*q := Nat.add_lt_add_right (low_lt a b) _
      _ = 2*(q+1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ 2*2^n := Nat.mul_le_mul_left 2 bound

def Binary.result (a b : Nat) : Binary → Nat
  | .add => a + b
  | .subtract => a - b
  | .multiply => a * b
  | .divide => a / b
  | .bitOr => orBits 31 a b

def Binary.holds (a b c : Nat) : Binary → Bool
  | .add => decide (c = a + b)
  | .subtract => decide (c + b = a)
  | .multiply => decide (c = a * b)
  | .divide => decide (b > 0 ∧ c * b = a)
  | .bitOr => decide (c = (orBits 31 a b))

def calculate (op : Binary) : Prim → Prim → Option Prim
  | .natural a, .natural b =>
    let c := op.result a b
    if a ≤ limit ∧ b ≤ limit ∧ c ≤ limit ∧ op.holds a b c = true then some (.natural c)
    else none
  | _, _ => none

private theorem in_range {n} (h : n ≤ limit) : n < 2^53 :=
  Nat.lt_of_le_of_lt h (by decide)

theorem calculate_exact {op a b c} (ok : calculate op a b = some c) :
    ∃ i j k, Whole a.datum i ∧ Whole b.datum j ∧ Whole c.datum k ∧
      i ≤ limit ∧ j ≤ limit ∧ k ≤ limit ∧ op.holds i j k = true := by
  cases a <;> cases b <;> try cases ok
  unfold calculate at ok
  dsimp only at ok
  split at ok
  · rename_i yes
    obtain ⟨hi,hj,hk,rel⟩ := yes
    cases ok
    exact ⟨_,_,_,whole_nat (in_range hi),whole_nat (in_range hj),
      whole_nat (in_range hk),hi,hj,hk,rel⟩
  · cases ok

theorem division_exact {x y z} (ok : calculate .divide x y = some z) :
    ∃ a b c, Whole x.datum a ∧ Whole y.datum b ∧ Whole z.datum c ∧ b > 0 ∧ c * b = a := by
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,rel⟩ := calculate_exact ok
  exact ⟨a,b,c,ha,hb,hc,of_decide_eq_true rel⟩

def Global.read : Global → String → Option Prim
  | .localVar x v, y => if x = y then some v else none
  | _, _ => none

def Operand.eval (g : Global) : Operand → Option Prim
  | .literal v => some v
  | .variable name => g.read name
  | .call name => if g = .emptyFunction name then some .undef else none

def Logic.takeRight (v : Prim) : Logic → Bool
  | .and => v.datum.truth
  | .or => !v.datum.truth
  | .nullish => v.datum.nullish

/-- Transient objects occur only in key position. Neither object escapes.
    Built-in ordinary ToPrimitive with hint string reaches the original
    Function.prototype.toString for a callable and Object.prototype.toString
    with the inherited "Generator" tag for a suspended generator object. -/
inductive Transient where
  | function (f : SourceFunction)
  | iterator (finish : Prim)

def generatorTag : Text := (bytes "[object Generator]").map Char.toNat

def Transient.string : Transient → Text
  | .function src => src.spelling
  | .iterator _ => generatorTag

def Transient.key (t : Transient) : Prim := .text t.string

def generatorActivation (finish : Prim) (owner receiver : ObjectId) : Activation :=
  ⟨owner,receiver,.undef,⟨[],{result := .value (.literal finish.datum)}⟩⟩

def Expression.eval (g : Global) : Expression → Option (Prim × Global)
  | .functionKey src => some ((Transient.function src).key,g)
  | .iteratorKey name =>
    match g with
    | .generator x finish =>
      if name = x then some ((Transient.iterator finish).key,g) else none
    | _ => none
  | .atom x => do return (← x.eval g,g)
  | .compute op x y => do
    let a ← x.eval g
    let b ← y.eval g
    return (← calculate op a b,g)
  | .choose x yes no => do
    let a ← x.eval g
    let v ← (if a.datum.truth then yes else no).eval g
    return (v,g)
  | .select op x y => do
    let a ← x.eval g
    if op.takeRight a then return (← y.eval g,g)
    return (a,g)
  | .write x y => do
    let _ ← g.read x
    let b ← y.eval g
    return (b,.localVar x b)
  | .update op x y => do
    let a ← g.read x
    let b ← y.eval g
    let v ← calculate op a b
    return (v,.localVar x v)
  | .shortAssign op x y => do
    let a ← g.read x
    if !op.takeRight a then return (a,g)
    let b ← y.eval g
    return (b,.localVar x b)

theorem source_key {form cs f rest} (ok : FunctionSource.capture form cs = some (f,rest))
    (g : Global) :
    ∃ chars, cs = chars ++ rest ∧
      FunctionSource.take (FunctionSource.expected form) cs = some (chars,rest) ∧
      Expression.eval g (.functionKey f) = some (.text (chars.map Char.toNat),g) := by
  obtain ⟨chars,split,parsed,_,spell⟩ := FunctionSource.exact_spelling ok
  refine ⟨chars,split,parsed,?_⟩
  change some (Prim.text f.spelling,g) = _
  rw [spell]

/-- The generator is suspended before the constant return, with no caller-
    visible mutation. Its identity is inaccessible after key conversion.
    The dummy owner and receiver cannot be observed in a constant body. -/
theorem generator_key (h : Store) (owner receiver : ObjectId) (name : String) (finish : Prim) :
    let a := generatorActivation finish owner receiver
    let allocation := Generators.allocate h a
    h.node allocation.1 = none ∧
    Generators.status allocation.2 allocation.1 = some (.suspendedStart a) ∧
    allocation.2.extra.cell = h.extra.cell ∧
    (∀ address, findSlot allocation.2 address = findSlot h address) ∧
    Expression.eval (.generator name finish) (.iteratorKey name) =
      some (.text generatorTag,.generator name finish) := by
  have start := Generators.suspended_start h (generatorActivation finish owner receiver)
  refine ⟨start.1,start.2.1,start.2.2.1,start.2.2.2,?_⟩
  change (if name = name then some ((Transient.iterator finish).key,Global.generator name finish)
    else none) = _
  rw [ite_eq_left (rfl : name = name)]
  rfl

theorem short_assignment_skips (op : Logic) (x : String) (a : Prim) (right : Operand)
    (skip : op.takeRight a = false) :
    Expression.eval (.localVar x a) (.shortAssign op x right) = some (a,.localVar x a) := by
  rw [Expression.eval,Global.read,ite_eq_left (rfl : x = x)]
  change (if !op.takeRight a then some (a,Global.localVar x a) else
    (right.eval (.localVar x a)).bind fun v => some (v,Global.localVar x v)) = _
  rw [skip]
  rfl

theorem short_assignment_puts (op : Logic) (x : String) (a b : Prim) (right : Operand)
    (take : op.takeRight a = true) (done : right.eval (.localVar x a) = some b) :
    Expression.eval (.localVar x a) (.shortAssign op x right) = some (b,.localVar x b) := by
  rw [Expression.eval,Global.read,ite_eq_left (rfl : x = x)]
  change (if !op.takeRight a then some (a,Global.localVar x a) else
    (right.eval (.localVar x a)).bind fun v => some (v,Global.localVar x v)) = _
  rw [take,done]
  rfl

theorem conditional_skips (g : Global) (x yes no : Operand) (a b : Prim)
    (condition : x.eval g = some a) (take : a.datum.truth = true) (done : yes.eval g = some b) :
    Expression.eval g (.choose x yes no) = some (b,g) := by
  simp only [Expression.eval,condition,Option.bind_eq_bind,Option.bind_some,take,ite_true,done]
  rfl

end JsProof.Test262.Classes.WithComputed

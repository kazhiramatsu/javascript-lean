import Test262FunctionResolutionParse
import Test262CompoundArithmetic
import Test262NumberText

/-!
Simple recursive ordinary functions. Resolution reads the active lexical environment at each call. Recursion is admitted only while that reference resolves to the installed closure. Each level owns a fresh parameter cell, so the caller reads its unchanged input after the nested return. The evaluator uses the shared binary64 operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

namespace Recursive

inductive Form | named | anonymous | declaration | inline
  deriving DecidableEq, Lean.ToExpr

def Form.target : Form → String
  | .named => "__exp__func"
  | .anonymous | .declaration => "__func"
  | .inline => "f"

def Form.stopping : Form → Nat
  | .inline => 0
  | _ => 1

def point (n : Number) : V := .primitive (.number n)

structure Closure where
  strict : Bool
  form : Form
  id : ObjectId
  outer : Env

def Closure.captured (c : Closure) : Env :=
  match c.form with
  | .named | .inline => (c.form.target,.object c.id) :: c.outer
  | _ => c.outer

def Closure.activation (c : Closure) (n : Number) :=
  enter c.strict ["arg"] [point n] c.captured

def Closure.recurse (c : Closure) (n : Number) :=
  (c.activation n).get c.form.target

def Closure.test (c : Closure) (n : Number) :=
  n.strictEqual (.ofNat c.form.stopping)

def Closure.baseValue (c : Closure) (n : Number) :=
  match c.form with
  | .inline => Number.ofNat 1
  | _ => n

def allocated (strict : Bool) (form : Form) : Closure :=
  ⟨strict,form,5,if form = .inline then [] else [("__func",.object 5)]⟩

theorem local_first (c : Closure) (n : Number) :
    (c.activation n).get "arg" = some (point n) ∧
    (c.activation n).captured = c.captured := ⟨rfl,rfl⟩

theorem separate (strict : Bool) (i : ObjectId) (outer : Env) (n : Number) :
    (Closure.mk strict .named i outer).recurse n = some (.object i) ∧
    (Closure.mk strict .inline i outer).recurse n = some (.object i) ∧
    (Closure.mk strict .anonymous i outer).recurse n = FunctionReturn.fetch "__func" outer ∧
    (Closure.mk strict .declaration i outer).recurse n = FunctionReturn.fetch "__func" outer :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem self (strict form n) :
    (allocated strict form).recurse n = some (.object 5) := by cases form <;> rfl

structure Answer where
  value : Number
  depth : Nat

def smaller (x : Number) := sum x (Number.ofNat 1).negate

def finish (r : Answer) (x : Number) : Option Answer := do
  let y ← product r.value x
  pure ⟨y,r.depth + 1⟩

def call (c : Closure) : Nat → Number → Option Answer
  | 0,_ => none
  | k+1,x =>
    if c.test x then some ⟨c.baseValue x,1⟩ else do
      guard (c.recurse x = some (.object c.id))
      let y ← smaller x
      let r ← call c k y
      finish r x

inductive Returns (c : Closure) : Number → Answer → Prop
  | base : c.test x = true → Returns c x ⟨c.baseValue x,1⟩
  | recursive : c.test x = false → c.recurse x = some (.object c.id) →
      smaller x = some y → Returns c y r → product r.value x = some z →
      Returns c x ⟨z,r.depth + 1⟩

theorem positive {c x r} (run : Returns c x r) : 0 < r.depth := by
  cases run <;> exact Nat.succ_pos _

theorem sound {c x r fuel} (ok : call c fuel x = some r) :
    Returns c x r ∧ r.depth ≤ fuel := by
  induction fuel generalizing x r with
  | zero => cases ok
  | succ k ih =>
    rw [call] at ok
    cases done : c.test x with
    | true =>
      rw [ite_eq_left done] at ok
      cases ok
      exact ⟨.base done,Nat.succ_le_succ (Nat.zero_le _)⟩
    | false =>
      rw [ite_eq_right (by rw [done]; decide)] at ok
      obtain ⟨_,bound,ok⟩ := unpack ok
      obtain ⟨y,sub,ok⟩ := unpack ok
      obtain ⟨inner,run,finish⟩ := unpack ok
      obtain ⟨z,mul,output⟩ := unpack finish
      cases output
      obtain ⟨trace,size⟩ := ih run
      exact ⟨.recursive done (ScopeEval.allowed bound) sub trace mul,Nat.succ_le_succ size⟩

theorem enabled {p : Prop} [Decidable p] (ok : p) : guard p = some () := by
  unfold guard
  rw [ite_eq_left ok]
  rfl

theorem complete {c x r fuel} (run : Returns c x r) (enough : r.depth ≤ fuel) :
    call c fuel x = some r := by
  induction run generalizing fuel with
  | base done =>
    cases fuel with
    | zero => cases enough
    | succ => rw [call,ite_eq_left done]
  | recursive done lookup sub _ mul ih =>
    cases fuel with
    | zero => cases enough
    | succ k =>
      rw [call,ite_eq_right (by rw [done]; decide)]
      exact repack (enabled lookup) (repack sub (repack (ih (Nat.le_of_succ_le_succ enough))
        (repack mul rfl)))

theorem call_iff {c x r fuel} :
    call c fuel x = some r ↔ Returns c x r ∧ r.depth ≤ fuel :=
  ⟨sound,fun h => complete h.1 h.2⟩

theorem unique {c x a b} (ha : Returns c x a) (hb : Returns c x b) : a = b := by
  have ra := complete ha (Nat.le_max_left a.depth b.depth)
  have rb := complete hb (Nat.le_max_right a.depth b.depth)
  exact Option.some.inj (ra.symm.trans rb)

theorem too_small {c x a k} (ok : Returns c x a) (short : k < a.depth) :
    call c k x = none := by
  cases result : call c k x with
  | none => rfl
  | some b =>
    obtain ⟨run,size⟩ := sound result
    cases unique ok run
    exact False.elim (Nat.not_le_of_lt short size)

end Recursive

end JsProof.Test262.FunctionCompute

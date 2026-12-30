import Test262RestArgumentsFlow

/-!
Observe the constructor by prototype lookup and test the registered array identity after the lookup. Observe length through the actual data property. Abort an unsupported call or lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestArguments
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)

inductive Expect where
  | size (n : Nat)
  | constructor
  deriving Repr, Lean.ToExpr

def Expect.prop : Expect → Key
  | .size _ => lengthKey
  | .constructor => key "constructor"

def Expect.value : Expect → V
  | .size n => num n
  | .constructor => .object arrayCtor

structure Probe where
  input : Input
  expected : Expect
  deriving Repr, Lean.ToExpr

def inspectArray (t : Realm) (i : ObjectId) (e : Expect) :=
  match Objects.get deny t i e.prop (.object i) 4 with
  | some (.normal v,u) => decide (v = e.value) && ArrayScripts.isArray u i
  | _ => false

def Read (t : Realm) (i : ObjectId) (e : Expect) :=
  ∃ u, Get deny t i e.prop (.object i) 4 (.normal e.value,u) ∧
    ArrayScripts.isArray u i = true

theorem observed (ok : inspectArray t i e = true) : Read t i e := by
  unfold inspectArray at ok
  cases hit : Objects.get deny t i e.prop (.object i) 4 with
  | none => rw [hit] at ok; cases ok
  | some out =>
    cases out with
    | mk tag u =>
    rw [hit] at ok
    cases tag with
    | normal v =>
      obtain ⟨same,yes⟩ := Bool.and_eq_true_iff.mp ok
      have eq : v = e.value := of_decide_eq_true same
      subst v
      exact ⟨u,get_iff.mpr hit,yes⟩
    | typeError | throwValue => cases ok

def Probe.check (p : Probe) :=
  match p.input.collect with
  | some (.normal xs,h) =>
    let ys := xs.drop p.input.lead
    decide (ys.length ≤ Arrays.maxLength) &&
      inspectArray (packed h ys) h.nodes.length p.expected
  | _ => false

def Probe.Ran (strict : Bool) (p : Probe) :=
  ∃ xs h, Entered strict p.input xs h ∧
    Read (packed h (xs.drop p.input.lead)) h.nodes.length p.expected

theorem probe (strict : Bool) {p : Probe} (ok : p.check = true) : p.Ran strict := by
  unfold Probe.check at ok
  cases hit : p.input.collect with
  | none => rw [hit] at ok;cases ok
  | some out =>
    cases out with
    | mk tag h =>
    rw [hit] at ok
    cases tag with
    | normal xs =>
      obtain ⟨small,read⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨xs,h,entered strict hit (of_decide_eq_true small),observed read⟩
    | typeError | throwValue => cases ok

abbrev Program := List Probe

def approved : Program → Bool
  | [] => false
  | p :: ps => p.check && ps.all Probe.check

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ p ≠ [] ∧ ∀ a ∈ p, a.Ran strict

theorem evaluated (strict : Bool) {p : Program} (ok : approved p = true) :
    Observed strict p := by
  have all : ∀ (xs : Program), xs.all Probe.check = true → ∀ a ∈ xs, a.Ran strict := by
    intro xs
    induction xs with
    | nil => intro _ a h; cases h
    | cons b bs ih =>
      intro yes a h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
      cases h with
      | head => exact probe strict head
      | tail _ h => exact ih tail _ h
  refine ⟨ok,?_,?_⟩
  · intro empty;cases empty;cases ok
  cases p with
  | nil => cases ok
  | cons a rest => exact all _ ok

end JsProof.Test262.RestArguments

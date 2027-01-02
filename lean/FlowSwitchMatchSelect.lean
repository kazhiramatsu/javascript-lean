import FlowTryCaseBlockRun
import Test262SwitchMatchValue

/-!
Strict comparison follows case evaluation. New boxes have distinct
identities. The isNaN projection records the call and determines only
whether its Boolean result can match. It does not fix a native function's
string representation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchMatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open SwitchMatch (V Term Key numeric)
open TryFlowComposition (Implements Block)
open GeneratorMeta (strict)
abbrev World := SwitchMatch.State
abbrev Atom := TryLoop.Value
variable {s t : World} {v : V} {k : Key} {r : TryFlow.Result Atom}

def term : Term → Code World V
  | .literal d => .done (.primitive d)
  | .x => .read fun s => fetch s.x fun i => .done (.object i)
  | .n => .read fun s => fetch s.n .done
  | .parseIntFn => .done (.object 0)
  | .isNaNFn => .done (.object 1)
  | .sum a b => require (a + b ≤ 2^53) (.done (numeric (a+b)))

theorem term_eq (a : Term) (s : World) :
    effect (term a) s = (a.eval s).map fun x => (x,s) := by
  cases a with
  | x => rw [term,effect,Term.eval]; cases s.x <;> rfl
  | n => rw [term,effect,Term.eval]; cases s.n <;> rfl
  | sum a b =>
    rw [term,require,Term.eval]
    by_cases h : a + b ≤ 2^53
    · rw [ite_eq_left h,ite_eq_left h]; rfl
    · rw [ite_eq_right h,ite_eq_right h]; rfl
  | _ => rfl

def allocate (n : Nat) : Code World V :=
  .read fun s => .write {s with boxes := n::s.boxes} (.done (.object s.fresh))

theorem allocate_eq (n : Nat) (s : World) : effect (allocate n) s = some (s.alloc n) := rfl

def compare (x : V) (read : Code World V) : Code World (Except Atom Bool) :=
  read.bind fun value => .done (.ok (strict x value))

def selector (x : V) : Key → Code World (Except Atom Bool)
  | .term a => compare x (term a)
  | .box n => compare x (allocate n)
  | .isNaN => .read fun s =>
    .write {s with calls := x::s.calls} (.done (.ok (SwitchMatch.flagMatch x)))

theorem selector_eq (x : V) : CaseBlockComposition.Tests (selector x) (SwitchMatch.selector x) := by
  intro key s
  cases key with
  | term a =>
    rw [selector,compare,sequence,term_eq,SwitchMatch.selector]
    cases a.eval s <;> rfl
  | box | isNaN => rfl

theorem fresh {obj n : Nat} (old : obj < s.fresh) :
    Trace (selector (.object obj) (.box n)) s (.ok false) (s.alloc n).2 := by
  rw [Trace,trace_iff,selector,compare,sequence,allocate_eq]
  change some ((.ok (strict (.object obj) (s.alloc n).1) : Except Atom Bool),(s.alloc n).2) = _
  rw [(SwitchMatch.new_identity s n obj old).1]

theorem predicate {b} (answer : SwitchMatch.Answer v b) :
    Trace (selector v .isNaN) s (.ok (strict v (.primitive (.flag b)))) {s with calls := v::s.calls} :=
  trace_iff.mpr ((selector_eq v .isNaN s).trans (SwitchMatch.predicate_selected answer s))

end JsProof.Test262.SwitchMatchComposition

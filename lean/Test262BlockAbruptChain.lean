import Test262BlockAbruptThrow

/-!
Nested throws and the per-catch comparisons execute in order. A failed comparison suppresses all subsequent tests. The optional unresolvable callee observation is separate and succeeds only via ReferenceError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockAbrupt
open ForOf.Lexical (Atom)
open Completions (Scalar)
open Values (Text)
open GeneratorMeta (repack unpack)

structure Test where
  code : Body
  unreachable : Text
  wanted : Scalar
  message : Text
  deriving Lean.ToExpr

def Test.step (t : Test) := statement t.code t.wanted
def Test.ok (t : Test) := agrees t.code t.wanted

def chain : List Test → Act
  | [] => TryFlow.empty
  | t::ts => follow t.step (chain ts)

def history : List Test → Log → Log
  | [],log => log
  | t::ts,log => history ts (seen t.code true log)

def value : List Test → Option Atom
  | [] => none
  | _::_ => some .undef

def verified : List Test → Bool
  | [] => true
  | t::ts => t.ok && verified ts

theorem completed {ts : List Test} (ok : verified ts = true) (s : Log) :
    chain ts s = some (.normal (value ts),history ts s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [verified,Bool.and_eq_true] at ok
    have first := TryFlow.run_iff.mpr (agrees_true (b := t.code) (v := t.wanted) ok.1 s)
    have rest := ih ok.2 (seen t.code true s)
    cases ts with
    | nil => exact empty_fills first rest
    | cons => exact present_wins first rest

theorem interrupted {ts : List Test} (err : verified ts = false) (s : Log) :
    ∃ trace, chain ts s = some (.thrown (.object 0),.failed::trace) := by
  induction ts generalizing s with
  | nil => cases err
  | cons t ts ih =>
    cases hit : t.ok with
    | false =>
      have fail := TryFlow.run_iff.mpr (agrees_false (b := t.code) (v := t.wanted) hit s)
      exact ⟨_,threw fail (chain ts)⟩
    | true =>
      rw [verified,hit,Bool.true_and] at err
      have first := TryFlow.run_iff.mpr (agrees_true (b := t.code) (v := t.wanted) hit s)
      obtain ⟨trace,rest⟩ := ih err (seen t.code true s)
      exact ⟨trace,follow_iff.mpr (.more first rest)⟩

theorem chain_iff {ts : List Test} {s log out} :
    chain ts s = some (.normal out,log) ↔
    verified ts = true ∧ out = value ts ∧ log = history ts s := by
  constructor
  · intro h
    cases ok : verified ts with
    | true =>
      have same := Option.some.inj (h.symm.trans (completed ok s))
      cases same
      exact ⟨rfl,rfl,rfl⟩
    | false =>
      obtain ⟨_,failure⟩ := interrupted ok s
      rw [failure] at h
      cases h
  · rintro ⟨ok,rfl,rfl⟩
    exact completed ok _

/-- The fresh realm has no binding or global property x. Evaluating x()
gets the callee before it can perform Call. The block and zero-argument
helper callback each add an empty declarative environment. -/
def reference (strict : Bool) (s : LexicalInit.Store) :=
  LexicalInit.throws .reference (LexicalInit.access strict [none,none] .read s)

theorem unresolved (strict : Bool) (s : LexicalInit.Store) :
    reference strict s = some (.unresolvable,s) := rfl

structure Program where
  probe : Bool
  first : Test
  rest : List Test
  deriving Lean.ToExpr

def Program.tests (p : Program) := p.first :: p.rest

def initial (probe : Bool) (s : Log) := if probe then Entry.reference :: s else s

def check (p : Program) :=
  (!p.probe || (reference false []).isSome) && verified p.tests

structure Observed (p : Program) : Prop where
  probe : p.probe = true → ∀ strict s, reference strict s = some (.unresolvable,s)
  normal : ∀ s, chain p.tests (initial p.probe s) =
    some (.normal (some .undef),history p.tests (initial p.probe s))

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun _ => unresolved,fun s => completed h (initial p.probe s)⟩
  · intro h
    refine ⟨?_,(chain_iff.mp (h.normal [])).1⟩
    rw [unresolved];exact Bool.or_true _

end JsProof.Test262.BlockAbrupt

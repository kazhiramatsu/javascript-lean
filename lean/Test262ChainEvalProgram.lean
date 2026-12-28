import Test262ChainEvalCall

/-!
Both calls are read-only and sequentially restore the caller. The last global lexical initializer records the arrow's result. checkFor_iff proves that the required observations are independent of Script strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainEval
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open EvalScopes (State Store Memory evaluator setCell lookupValue load Loaded)

def value (s : Text) : V := .primitive (.text s)

structure Program where
  outer : Text
  localA : Text
  firstSource : Text
  firstExpected : Text
  firstMessage : Text
  secondSource : Text
  arg : Text
  secondExpected : Text
  secondMessage : Text
  deriving Lean.ToExpr

/-- No closure retains the local binding on either return. Discarding
the private top cell restores the caller's exact observable state. -/
def leave (outer : V) (h : Store) : State :=
  {root outer with heap := {h with extra := h.extra.tail}}

theorem restored {c strict outer inner text v t}
    (ok : client c strict outer inner text = some (.normal v,t)) :
    leave outer t = root outer := by
  obtain ⟨_,eq⟩ := client_iff.mp ok
  cases eq
  cases c <;> rfl

def probe (c : Caller) (strict : Bool) (outer inner source expected : Text) : Bool :=
  match client c strict (value outer) (value inner) source with
  | some (.normal v,_) => decide (v = value expected)
  | _ => false

theorem probe_iff {c strict outer inner source expected} :
    probe c strict outer inner source expected = true ↔
      CheckedSource source ∧ expected = outer := by
  constructor
  · intro ok
    unfold probe at ok
    cases invoked : client c strict (value outer) (value inner) source with
    | none => rw [invoked] at ok;cases ok
    | some out =>
      obtain ⟨checked,rfl⟩ := client_iff.mp invoked
      rw [invoked] at ok
      have same : value outer = value expected := of_decide_eq_true ok
      cases same
      exact ⟨checked,rfl⟩
  · rintro ⟨src,equal⟩
    subst expected
    rw [probe,via_global c strict (value outer) (value inner) src]
    exact decide_eq_true (Eq.refl (value outer))

def checkFor (strict : Bool) (p : Program) :=
  probe .ordinary strict p.outer p.localA p.firstSource p.firstExpected &&
  probe .arrow strict p.outer p.arg p.secondSource p.secondExpected

def check (p : Program) := checkFor false p

def Valid (p : Program) : Prop :=
  (CheckedSource p.firstSource ∧ p.firstExpected = p.outer) ∧
  (CheckedSource p.secondSource ∧ p.secondExpected = p.outer)

theorem checkFor_iff (strict : Bool) (p : Program) : checkFor strict p = true ↔ Valid p := by
  rw [checkFor,Bool.and_eq_true,probe_iff,probe_iff]
  rfl

def after (p : Program) := (root (value p.outer)).bind 0 "b" (value p.secondExpected)

structure Effects (strict : Bool) (p : Program) : Prop where
  sources : Valid p
  fn : Loaded (root (value p.outer)) strict "fn" EvalScopes.testcase (root (value p.outer))
  localCall : ∃ t, client .ordinary strict (value p.outer) (value p.localA) p.firstSource =
    some (.normal (value p.firstExpected),t) ∧ leave (value p.outer) t = root (value p.outer)
  arrow : ∃ t, client .arrow strict (value p.outer) (value p.arg) p.secondSource =
    some (.normal (value p.secondExpected),t) ∧ leave (value p.outer) t = root (value p.outer)
  readB : Loaded (after p) strict "b" (value p.secondExpected) (after p)
  preserved : Loaded (after p) strict "a" (value p.outer) (after p)

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  rw [check,checkFor_iff]
  constructor
  · intro ok
    have first := via_global .ordinary strict (value p.outer) (value p.localA) ok.1.1
    have second := via_global .arrow strict (value p.outer) (value p.arg) ok.2.1
    refine ⟨ok,(before_global _ _).1,?_,?_,?_,?_⟩
    · rw [ok.1.2]
      exact ⟨_,first,restored first⟩
    · rw [ok.2.2]
      exact ⟨_,second,restored second⟩
    · exact EvalScopes.load_iff.mp (by cases strict <;> rfl)
    · exact EvalScopes.load_iff.mp (by cases strict <;> rfl)
  · exact fun ok => ok.sources

theorem different {c strict outer inner text v t} (different : outer ≠ inner)
    (ok : client c strict outer inner text = some (.normal v,t)) : v ≠ inner := by
  obtain ⟨_,eq⟩ := client_iff.mp ok
  cases eq
  exact different

end JsProof.Test262.ChainEval

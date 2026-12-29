import Test262ActivationScopeParameter

/-!
The strict case checks the actual inherited constructors on two distinct errors. The parameter case decodes the supplied source, compares the body x with its expected value and preserves the outer binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ActivationScope
open GeneratorMeta (V key ascii num str flag unpack repack)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexEval (Reader)
open ObjectBox (World put)
open CompoundEnv (referenceError referenceMatch)

inductive Program where
  | block (branch : Branch)
  | parameter (request : Request)
  deriving Lean.ToExpr

inductive Output where
  | caught (trial : Trial)
  | parameter (s : Text) (post : Transfer)

def run (strict : Bool) : Program → Option Output
  | .block b => do
    let t ← strictBlock strict b
    some (.caught t)
  | .parameter r => do
    let s ← decode r.argument
    let post ← prepare strict r.outer s literal r.position
    let x ← post.frame.get "x"
    if Properties.same x (text r.expected) then some (.parameter s post) else none

inductive Runs (strict : Bool) : Program → Output → Prop
  | captured : strict = true → Runs strict (.block b) (.caught trace)
  | parameter : decode r.argument = some s → (if strict then r.outer else s) = r.expected →
      Runs strict (.parameter r) (.parameter s (expected strict r.outer s r.position))

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    cases p with
    | block b =>
      rw [run] at ok
      obtain ⟨_,block,done⟩ := unpack ok
      obtain ⟨mode,rfl⟩ := block_iff.mp block
      cases done
      exact .captured mode
    | parameter r =>
      rw [run] at ok
      obtain ⟨s,parsed,ok⟩ := unpack ok
      obtain ⟨post,ready,ok⟩ := unpack ok
      rw [ordering] at ready
      cases ready
      obtain ⟨x,read,ok⟩ := unpack ok
      rw [(isolation ..).1] at read
      split at ok
      next equal =>
        cases ok
        have eq := (Option.some.inj read).trans ((Properties.same_iff ..).mp equal)
        exact .parameter parsed (Values.Datum.text.inj (Objects.Value.primitive.inj eq))
      next => cases ok
  · intro ok
    cases ok with
    | captured mode => exact repack (block_iff.mpr ⟨mode,rfl⟩) rfl
    | parameter parsed wanted =>
      refine repack parsed (repack (ordering ..) (repack (isolation ..).1 ?_))
      exact ite_eq_left ((Properties.same_iff ..).mpr (congrArg text wanted))

theorem Runs.unique (a : Runs strict p x) (b : Runs strict p y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Runs.parameter_effect (ok : Runs strict (.parameter r) out) :
    ∃ s t, out = .parameter s t ∧ AnnexConflict.Decoded inner [r.argument] s ∧
      prepare strict r.outer s literal r.position = some t ∧
      t.events = r.position.order ∧ t.frame.get "x" = some (text r.expected) ∧
      t.frame.get "ignored" = some .undef ∧
      FunctionReturn.fetch "x" t.frame.captured = some (text r.outer) := by
  cases ok with
  | parameter parsed answer =>
    rename_i s
    obtain ⟨read,ignored,outer⟩ := isolation strict r.outer s r.position
    rw [answer] at read
    exact ⟨_,_,rfl,source parsed,ordering ..,rfl,read,ignored,outer⟩

theorem Runs.block_effect (ok : Runs strict (.block b) out) :
    strict = true ∧ execute b initial = some trace ∧ out = .caught trace ∧
    ObjectBox.lookup last "err1" = some (.object 24) ∧
    ObjectBox.lookup last "err2" = some (.object 27) ∧
    Objects.Value.object 24 ≠ .object 27 ∧ ObjectBox.lookup last "f" = none ∧
    observed last "err1" = true ∧ observed last "err2" = true := by
  cases ok with
  | captured mode => exact ⟨mode,exact_trace _,rfl,reference_errors.2.2⟩

end JsProof.Test262.ActivationScope

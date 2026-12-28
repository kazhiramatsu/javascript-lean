import Test262BlockAbruptSequence
import Test262IfChoiceRule
import Test262GeneratorMetaEval
import Test262LexicalInitAttempt
import Test262CompletionsOuter

/-!
The first thrown literal controls the catch even across nested blocks. A reverse history records block entry and exit, the thrown value and the strict comparison. A failing diagnostic is represented by an opaque Test262Error identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockAbrupt
open ForOf.Lexical (Atom)
open Completions (Scalar)
open GeneratorMeta (unpack repack)

inductive Entry where
  | openBlock
  | raised (v : Scalar)
  | closeBlock
  | bound (value : Atom)
  | checked (matchResult : Bool)
  | failed
  | reference
  deriving DecidableEq

abbrev Log := List Entry
abbrev Act := TryFlow.Action Log Atom

inductive Body where
  | literal (v : Scalar)
  | block (inner : Body)
  | more (left right : Body)
  deriving Lean.ToExpr

def Body.first : Body → Scalar
  | .literal v => v
  | .block b | .more b _ => b.first

def Body.path : Body → Log → Log
  | .literal v, log => .raised v :: log
  | .block b, log => .closeBlock :: b.path (.openBlock :: log)
  | .more b _, log => b.path log

def nested (a : Act) : Act := fun s => do
  let (out,t) ← a (.openBlock :: s)
  pure (out,.closeBlock :: t)

def Body.eval : Body → Act
  | .literal v => fun log => some (.thrown (.primitive v.datum),.raised v :: log)
  | .block b => nested b.eval
  | .more a b => follow a.eval b.eval

theorem first_only (b : Body) (s : Log) :
    b.eval s = some (.thrown (.primitive b.first.datum),b.path s) := by
  induction b generalizing s with
  | literal => rfl
  | block b ih => exact repack (ih (.openBlock :: s)) rfl
  | more a _ left _ => exact threw (left s) _

theorem arbitrary_suffix (b : Body) (s : Log) (tail : Act) :
    follow b.eval tail s = some (.thrown (.primitive b.first.datum),b.path s) :=
  threw (first_only b s) _

def diagnostics : Act := fun log => some (.thrown (.object 0),.failed :: log)

def notEqual (got : Atom) (expected : Scalar) : TryFlow.Test Log Atom := fun log =>
  let matchesValue := GeneratorMeta.strict got (.primitive expected.datum)
  some (.ok (.primitive (.flag (!matchesValue))),.checked matchesValue :: .bound got :: log)

def handler (expected : Scalar) : TryFlow.Handler Log Atom :=
  fun got => TryFlow.condition .undef Objects.Properties.truthy (notEqual got expected)
    diagnostics TryFlow.empty

def seen (b : Body) (ok : Bool) (s : Log) :=
  Entry.checked ok :: Entry.bound (.primitive b.first.datum) :: b.path s

def agrees (b : Body) (v : Scalar) :=
  GeneratorMeta.strict (.primitive b.first.datum) (.primitive v.datum)

def statement (b : Body) (v : Scalar) : Act :=
  TryFlow.run .undef (follow b.eval diagnostics) (some (handler v)) none

theorem agrees_true {b v} (ok : agrees b v = true) (s : Log) :
    TryFlow.Execution .undef (follow b.eval diagnostics) (some (handler v)) none s
      (.normal (some .undef),seen b true s) := by
  apply TryFlow.caught (e := .normal (some .undef)) (arbitrary_suffix _ _ _)
  apply TryFlow.condition_iff.mpr
  refine .right (x := .primitive (.flag false)) (result := (.normal none,seen b true s)) ?_ rfl rfl
  change some ((Except.ok (.primitive (.flag (!agrees b v))) : Except Atom Atom),seen b (agrees b v) s) = _
  rw [ok];rfl

theorem agrees_false {b v} (bad : agrees b v = false) (s : Log) :
    TryFlow.Execution .undef (follow b.eval diagnostics) (some (handler v)) none s
      (.thrown (.object 0),.failed :: seen b false s) := by
  apply TryFlow.caught (e := .thrown (.object 0)) (arbitrary_suffix _ _ _)
  apply TryFlow.condition_iff.mpr
  refine .left (x := Objects.Value.primitive (.flag true))
    (result := (TryFlow.Result.thrown (Objects.Value.object 0),Entry.failed :: seen b false s)) ?_ rfl rfl
  change some ((Except.ok (.primitive (.flag (!agrees b v))) : Except Atom Atom),seen b (agrees b v) s) = _
  rw [bad];rfl

theorem caught_iff {b v s} {out : Option Atom × Log} :
    statement b v s = some (.normal out.1,out.2) ↔
      agrees b v = true ∧ out = (some .undef,seen b true s) := by
  constructor
  · intro h
    cases eq : agrees b v with
    | false =>
      have absurd := Option.some.inj (h.symm.trans (TryFlow.run_iff.mpr (agrees_false eq s)))
      cases absurd
    | true =>
      have same := Option.some.inj (h.symm.trans (TryFlow.run_iff.mpr (agrees_true eq s)))
      exact ⟨rfl,Prod.ext (TryFlow.Result.normal.inj (congrArg Prod.fst same)) (congrArg (Prod.snd (α := TryFlow.Result Atom)) same)⟩
  · rintro ⟨ok,rfl⟩
    exact TryFlow.run_iff.mpr (agrees_true ok s)

end JsProof.Test262.BlockAbrupt

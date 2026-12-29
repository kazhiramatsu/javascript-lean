import Test262AtomicCellWord

/-!
A successful sequence identifies every ordinal, supplied operand and observed return. The checked equality of boxed values implies SameValue for each explicit assertion, including the Object.is assertion. Discarded results are restricted to ordinary assignments by the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

inductive Claim where
  | discard
  | same (expected : Scalar)
  | identity (expected : Scalar)
  deriving Lean.ToExpr, Repr, DecidableEq

structure Call where
  step : Step
  check : Claim
  deriving Lean.ToExpr, Repr, DecidableEq

def expected (f : Format) (n : Int) (x : Scalar) : Bool :=
  decide (x ≠ .negativeZero) && decide (integer f x = some n)

theorem expected_sound {f n x} (ok : expected f n x = true) :
    f.box n = x.value := by
  obtain ⟨nonzero,arg⟩ := (Bool.and_eq_true _ _).mp ok
  have ne : x ≠ .negativeZero := of_decide_eq_true nonzero
  rcases (checked_integer (of_decide_eq_true arg)).2 with ⟨v,_⟩|⟨minus,_⟩
  · exact v.symm
  · exact (ne minus).elim

def Claim.holds (f : Format) (r : Reply) : Claim → Bool
  | .discard => true
  | .same x | .identity x => expected f r.result x

def Claim.Observed (v : Objects.Value) : Claim → Prop
  | .discard => True
  | .same x | .identity x => v = x.value

theorem Claim.observed {f r c} (ok : Claim.holds f r c = true) :
    c.Observed (f.box r.result) := by
  cases c with
  | discard => exact True.intro
  | _ => exact expected_sound ok

structure Record where
  call : Call
  prior : Nat
  reply : Reply
  deriving Repr, DecidableEq

def Record.Checked (f : Format) (r : Record) :=
  Transfer f r.prior r.call.step r.reply ∧ r.call.check.holds f r.reply = true

structure Log where
  records : List Record
  final : Nat
  deriving Repr, DecidableEq

def execute (f : Format) : List Call → Nat → Option Log
  | [],before => some ⟨[],before⟩
  | c :: rest,before => do
    let reply ← transfer f before c.step
    guard (c.check.holds f reply)
    let tail ← execute f rest reply.word
    pure ⟨⟨c,before,reply⟩::tail.records,tail.final⟩

inductive Executes (f : Format) : List Call → Nat → Log → Prop where
  | done : Executes f [] n ⟨[],n⟩
  | next : Transfer f before c.step reply → c.check.holds f reply = true →
      Executes f tail reply.word more →
      Executes f (c :: tail) before ⟨⟨c,before,reply⟩::more.records,more.final⟩

theorem execute_iff : execute f code before = some log ↔ Executes f code before log := by
  constructor
  · induction code generalizing before log with
    | nil => intro ok;cases ok;exact .done
    | cons c cs ih =>
      intro ok
      obtain ⟨reply,first,tail⟩ := unpack ok
      obtain ⟨_,observed,rest⟩ := unpack tail
      obtain ⟨more,run,eq⟩ := unpack rest
      cases eq
      exact .next (transfer_iff.mp first) (GeneratorMeta.guarded observed) (ih run)
  · intro ok
    induction ok with
    | done => rfl
    | next first observed _ ih =>
      refine repack (transfer_iff.mpr first) (repack (x:=()) ?_ (repack ih rfl))
      rw [observed]
      rfl

theorem Executes.sequence (ok : Executes f code before log) :
    log.records.map Record.call = code := by
  induction ok with
  | done => rfl
  | next _ _ _ ih =>
    rw [List.map_cons]
    exact congrArg (List.cons _) ih

theorem Executes.entry (ok : Executes f code before log) (mem : r ∈ log.records) :
    r.Checked f ∧ r.call.check.Observed (f.box r.reply.result) := by
  induction ok with
  | done => cases mem
  | next move seen _ ih =>
    cases mem with
    | head => exact ⟨⟨move,seen⟩,Claim.observed seen⟩
    | tail _ old => exact ih old

theorem Executes.unique (x : Executes f code before a) (y : Executes f code before b) : a = b :=
  Option.some.inj ((execute_iff.mpr x).symm.trans (execute_iff.mpr y))

end JsProof.Test262.AtomicCell

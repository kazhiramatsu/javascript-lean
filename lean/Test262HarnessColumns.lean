import Test262HarnessRosterRead
import Test262ByteConversions

/-!
The self-test obtains actual array lengths from the separately parsed helper. Each assertion also retains the pointwise conversion proof for the selected column.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessColumns
open ByteConversions (Table Field Valid)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
abbrev lex := HarnessRoster.lex

structure Program where
  threshold : Nat
  queries : List Field
  deriving Repr, Lean.ToExpr

def lookup (name : String) : List Field → Option Field
  | [] => none
  | f::fs => if name = f.name then some f else lookup name fs

def queries : Nat → Tokens → Option (List Field)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let ⟨.word name,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "values",
      .dot,.word "length",.comma,.word "expected",.dot] t | none
    let f ← lookup name ByteConversions.fields
    let (_,t) ← textToken (← take [.dot,.word "length",.comma] t)
    pure (f :: (← queries n (← take [.rp,.semi] t)))

def parse (t : Tokens) : Option Program := do
  let (bound,t) ← numberToken (← take [.word "var",.word "values",.eq,.word "byteConversionValues",
    .dot,.word "values",.semi,.word "var",.word "expected",.eq,.word "byteConversionValues",
    .dot,.word "expected",.semi,.word "assert",.lp,.word "values",.dot,.word "length",.word "#gt"] t)
  guard (bound < 10000)
  pure ⟨bound,← queries 24 (← take [.rp,.semi] t)⟩

inductive Observed (t : Table) : List Field → Prop where
  | done : Observed t []
  | next (same : t.values.length = (t.expected f).length)
      (aligned : ByteConversions.Aligned f t.values (t.expected f))
      (rest : Observed t fs) : Observed t (f::fs)

theorem measured (ok : Valid t) (fs : List Field) : Observed t fs := by
  induction fs with
  | nil => exact .done
  | cons f fs rest => exact .next (ok.length.trans (ok.counts f).symm) (ok.aligned f) rest

structure Runs (p : Program) (t : Table) : Prop where
  valid : Valid t
  positive : p.threshold < t.values.length
  nonempty : p.queries ≠ []
  calls : Observed t p.queries

def approved (p : Program) := decide (p.threshold < 56 ∧ p.queries ≠ [])

theorem approved_iff (verified : Valid t) : approved p = true ↔ Runs p t := by
  rw [approved,decide_eq_true_eq,← verified.length]
  exact ⟨fun test => ⟨verified,test.1,test.2,measured verified _⟩,
    fun ok => ⟨ok.positive,ok.nonempty⟩⟩


def Pass (helper : String) (strict : Bool) (source : String) :=
  ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧
    ByteConversions.Parsed helper t ∧ Runs p t

theorem verified {helper raw header body : String} {ts p}
    (valid : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass helper strict (script strict raw) := by
  obtain ⟨t,table,checks⟩ := valid
  exact ⟨ts,p,t,lexedWith lex bind comment tokens strict,parsed,table,(approved_iff checks).mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧
      ByteConversions.Parsed helper t ∧ ByteConversions.Valid t ∧ approved p = true := by
  obtain ⟨ts,p,t,spell,read,table,run⟩ := ok
  exact ⟨ts,p,t,spell,read,table,run.valid,(approved_iff run.valid).mpr run⟩

end JsProof.Test262.HarnessColumns

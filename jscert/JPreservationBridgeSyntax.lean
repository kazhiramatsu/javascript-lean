import JPreservationBridgeValue
import JPreservationSeriesHandler
import Test262CompletionFlow

/-!
Shared syntax for comparing the inner scripts consumed by the Test262
completion driver. Every branch has independent translations to both
ASTs. The lexical spelling is kept too, because Flow.read omits catch
parameter names and represents an omitted else with a blank statement.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)


inductive Constant where
  | number (n : Nat)
  | boolean (b : Bool)
  | null
  | string (u : Values.Text) (valid : Values.Text.Representable u)

def Constant.value : Constant → Scalar
  | .number n => .num n
  | .boolean b => .bool b
  | .null => .null
  | .string u _ => .text u

def Constant.token : Constant → Lexeme
  | .number n => .number n
  | .boolean b => .word (if b then "true" else "false")
  | .null => .word "null"
  | .string u _ => .str u

def Constant.term : Constant → T
  | .number n => .node "literal_number" [num (.ofNat n)]
  | .boolean b => .node "literal_bool" [flag b]
  | .null => atom "literal_null"
  | .string u _ => .node "literal_string" [units u]

theorem Constant.literal (x : Constant) : Literal x.term (scalar x.value) := by
  cases x with
  | number n => exact .number (.ofNat n)
  | boolean b => exact .boolean b
  | null => exact .null
  | string u ok => exact .text u ok

theorem Constant.defined (x : Constant) : x.value.datum ≠ Values.Datum.undef := by
  cases x <;> intro bad <;> cases bad

abbrev Arm := List Constant

def output : Arm → Option Scalar
  | [] => none
  | a :: xs => (output xs).or (some a.value)

def words (xs : Arm) := xs.flatMap fun a => [a.token,Lexeme.semi]
def braces (xs : Arm) := Lexeme.lc :: (words xs ++ [.rc])
def terms (xs : Arm) := xs.map fun a => Series.evaluate a.term
def block (xs : Arm) := Sequence.block (terms xs)
def values (xs : Arm) := xs.map fun a => Statement.value a.value
def statements (xs : Arm) := Statement.block (values xs)

theorem output_defined (xs : Arm) {v : Scalar} (h : output xs = some v) :
    v.datum ≠ Values.Datum.undef := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [output] at h
    cases e : output xs with
    | none =>
      rw [e] at h
      cases h
      exact a.defined
    | some z =>
      rw [e] at h
      cases h
      exact ih e

/-- The inner reader validates both names but erases them from its AST. -/
inductive Binder where
  | e | err

def Binder.name : Binder → String
  | .e => "e"
  | .err => "err"

def Binder.key : Binder → T
  | .e => units [101]
  | .err => units [101,114,114]

theorem Binder.valid (b : Binder) : Name b.key := by
  cases b
  · exact ⟨[101],rfl,by simp [Values.Text.Valid],by decide⟩
  · exact ⟨[101,114,114],rfl,by simp [Values.Text.Valid],by decide⟩

inductive Construct where
  | choice (cond : Bool) (yes : Arm) (no : Option Arm)
  | idle (body : Arm)
  | stop (body : Arm)
  | protect (body cleanup : Arm)
  | skipped (body : Arm) (binder : Binder) (handler : Arm) (cleanup : Option Arm)
  | caught (reason : Constant) (binder : Binder) (handler : Arm) (cleanup : Option Arm)

def Construct.tokens : Construct → List Lexeme
  | .choice b a alt => [.word "if",.lp,(Constant.boolean b).token,.rp] ++ braces a ++
      (match alt with | none => [] | some c => .word "else" :: braces c)
  | .idle a => [.word "while",.lp,.word "false",.rp] ++ braces a
  | .stop a => [.word "while",.lp,.word "true",.rp,.lc] ++ words a ++ [.word "break",.semi,.rc]
  | .protect a f => [.word "try"] ++ braces a ++ [.word "finally"] ++ braces f
  | .skipped a k h f =>
    [.word "try"] ++ braces a ++ [.word "catch",.lp,.word k.name,.rp] ++
      braces h ++ (match f with | none => [] | some c => .word "finally" :: braces c)
  | .caught r k h f =>
    [.word "try",.lc,.word "throw",r.token,.semi,.rc,.word "catch",.lp,.word k.name,.rp] ++
      braces h ++ (match f with | none => [] | some c => .word "finally" :: braces c)

def Construct.statement : Construct → Statement
  | .choice b a alt => .choose (.literal (.bool b)) (statements a)
      ((alt.map statements).getD .blank)
  | .idle a => .loop .none (.literal (.bool false)) .none (statements a)
  | .stop a => .loop .none (.literal (.bool true)) .none
      (.block (values a ++ [.jump (.stop none)]))
  | .protect a f => .attempt (statements a) none (some (statements f))
  | .skipped a _ h f => .attempt (statements a) (some (statements h)) (f.map statements)
  | .caught r _ h f => .attempt (.block [.raise r.value]) (some (statements h)) (f.map statements)

def Construct.flow (p : Construct) (prior : Constant) : Completions.Flow.Script :=
  ⟨[],.none,.block [.value prior.value,p.statement]⟩

def optional : Option Arm → T
  | none => absent
  | some c => present (block c)

def exit := T.node "stat_break" [emptyLab]

def Construct.ast (labs : T) : Construct → T
  | .choice b a alt => Branch.branch (Branch.literal b).val (block a) (optional alt)
  | .idle a => Loop.loop labs (Branch.literal false).val (block a)
  | .stop a => Loop.loop labs (Branch.literal true).val (Sequence.block (terms a ++ [exit]))
  | .protect a f => Control.protect (block a) (block f)
  | .skipped a k h f => Catch.recover (block a) k.key (block h) (optional f)
  | .caught r k h f => Catch.recover (Sequence.block [Series.raise r.term]) k.key (block h)
      (optional f)

def Construct.raw (p : Construct) := p.ast nilV
def Construct.code (p : Construct) := p.ast Loop.plain

def Construct.source (p : Construct) (prior : Constant) : List Lexeme :=
  prior.token :: .semi :: p.tokens

/-- Bind the translated ASTs to a single decoded, completely scanned
    script accepted by the actual Test262 reader. This profile uses
    explicit semicolons. The reader still checks restricted line breaks. -/
def Shared (strict : Bool) (src : Values.Text) (prior : Constant) (p : Construct) :=
  ∃ ts, Completions.nested src = some ts ∧ ts.map Runtime.Token.lexeme = p.source prior ∧
    Completions.Flow.read false strict ts = some (p.flow prior)

end JsProof.JSCert.Typed.Invariant.Script.Comparison

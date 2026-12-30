import Test262AsyncSourceTextRead
import Test262SmAsyncConstructRealm

/-!
Source capture excludes the assertion, grouping parentheses and object-literal braces. Include raw leading async and every intervening comment, space and line terminator through the last token of the matched definition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncString
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take tight capture literal stringify Definition)
open GeneratorMeta (fn hidden unpack repack)

abbrev lex := AsyncSourceText.lexAll

inductive Form where
  | declaration | expression | concise | block | method
  deriving Repr, DecidableEq, Lean.ToExpr

def Form.title : Form → String
  | .declaration => "f1" | .method => "foo" | _ => ""

def Form.head : Form → List Lexeme
  | .declaration => [.word "function",.word "f1"]
  | .expression => [.word "function"]
  | .method => [.word "foo"]
  | _ => []

def params : List Lexeme := [.lp,.word "a",.comma,.word "b",.comma,.word "c",.rp]
def braced : List Lexeme := [.lc,.word "await",.word "a",.semi,.rc]

def consume (f : Form) (ts : Tokens) : Option Tokens := do
  let u ← take (f.head ++ params) (←tight (←take [.word "async"] ts))
  match f with
  | .concise => take [.arrow,.word "await",.word "a"] (←tight u)
  | .block => take (.arrow::braced) (←tight u)
  | _ => take braced u

def extract (f : Form) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← consume f ts
  pure (←capture ts t,t)

theorem extracted {f ts slice t} (ok : extract f ts = some (slice,t)) (trivia : Text) :
    consume f ts = some t ∧
    (∃ first inside, ts = first :: (inside ++ t) ∧
      slice = first.raw ++ inside.flatMap Token.render) ∧
    (∃ lead, (Stream.mk ts trivia).render = lead ++ slice ++ (Stream.mk t trivia).render) := by
  obtain ⟨_,consumed,ok⟩ := unpack ok
  obtain ⟨_,captured,ok⟩ := unpack ok
  cases ok
  exact ⟨consumed,AsyncSourceText.captured captured,AsyncSourceText.source_bounds captured⟩

structure Query where
  form : Form
  slice : Text
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Program := List Query

def assertion : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def leading (f : Form) : Tokens → Option Tokens :=
  take (match f with
  | .declaration => []
  | .expression => assertion
  | .concise | .block => assertion ++ [.lp]
  | .method => assertion ++ [.lc])

def through : Form → List Lexeme
  | .declaration => assertion ++ [.word "f1"]
  | .expression => []
  | .concise | .block => [.rp]
  | .method => [.rc,.dot,.word "foo"]

def query (f : Form) (ts : Tokens) : Option (Query × Tokens) := do
  let (s,t) ← extract f (←leading f ts)
  let (expected,u) ← literal (←take (through f ++ [.dot,.word "toString",.lp,.rp,.comma]) t)
  pure (⟨f,s,expected⟩,←take [.rp,.semi] u)

def sequence : List Form → Tokens → Option Program
  | [],[] => some []
  | [],_::_ => none
  | f::fs,ts => do
    let (q,t) ← query f ts
    pure (q::(←sequence fs t))

def forms : List Form := [.declaration,.expression,.concise,.block,.method]
def parse (s : Stream) := sequence forms s.tokens

def Captured (q : Query) :=
  ∃ ts t, consume q.form ts = some t ∧ capture ts t = some q.slice

theorem sequence.captured (read : sequence fs ts = some qs) (atSite : q ∈ qs) :
    Captured q := by
  induction fs generalizing ts qs with
  | nil => cases ts with
    | nil => cases read;cases atSite
    | cons => cases read
  | cons f fs ih =>
    rw [sequence] at read
    obtain ⟨⟨head,t⟩,seen,read⟩ := unpack read
    obtain ⟨qs,rest,ok⟩ := unpack read
    cases ok
    cases atSite with
    | head =>
      obtain ⟨input,_,seen⟩ := unpack seen
      obtain ⟨⟨slice,after⟩,hit,seen⟩ := unpack seen
      obtain ⟨_,_,seen⟩ := unpack seen
      obtain ⟨_,_,seen⟩ := unpack seen
      obtain ⟨_,_,seen⟩ := unpack seen
      cases seen
      obtain ⟨_,x,hit⟩ := unpack hit
      obtain ⟨_,y,e⟩ := unpack hit
      cases e
      exact ⟨_,_,x,y⟩
    | tail _ more => exact ih rest more

end JsProof.Test262.SmAsyncString

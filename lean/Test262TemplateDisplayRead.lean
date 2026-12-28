import Test262TemplateDisplayRun

/-!
Retain the exact backtick-delimited text while choosing lexical goals.
Arithmetic operands go through the template scanner again. Each RegExp
literal is parsed with the class-sensitive RegExp delimiter scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateDisplay
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open Objects.RegExpDisplay (Render Original)
open ArrowTemplate (Equivalent equivalent_iff plain readSource Query initial first second)
open StringScripts (World)
open TemplateSteps

abbrev lex := ArrowTemplate.lex

namespace Read
open ArrowTemplate.Read (template message interpolation)
open ArrowBindings.Read (assertion)

def rawText (xs : List Char) : Option (Literal Datum) := do
  let .ok ts := TemplateValues.lex (String.ofList ('`'::xs ++ ['`'])) | none
  let (l,[]) ← TemplateExpressions.Read.text TemplateExpressions.Read.simple ts | none
  pure l

def expression : Reader Division.Term := fun ts => do
  let (s,t) ← template ts
  let l ← rawText s
  let (v,t) ← TemplateSteps.Read.natural (← take [.word "/"] t)
  let (vs,t) ← TemplateSteps.Read.more (t.length+1) t
  pure (⟨l,v,vs⟩,t)

def grouped : Reader Division.Term
  | ⟨.lp,_⟩::t => do
    let (v,t) ← expression t
    pure (v,← take [.rp] t)
  | t => expression t

def test (name : String) : Reader Division.Probe := fun ts => do
  let (q,t) ← grouped (← take [.word "var",.word name,.eq] ts)
  let t ← take [.word name,.comma] (← assertion (← take [.semi] t))
  let (v,t) ← TemplateSteps.Read.expected t
  pure (⟨name,q,none,v⟩,← message t)

/-- Keep the bytes of both bodies. Whitespace and comments within a
pattern are not part of ordinary Script trivia. The delimiter must be
followed immediately by .source and the end of its substitution. -/
def pair : List Char → Option Unit
  | '$'::'{'::'/'::xs => do
    let (cs,'.'::'s'::'o'::'u'::'r'::'c'::'e'::'}'::rest) ←
      RegExpDelimiterScan.body (xs.length+1) false xs | none
    let s ← RegExpPatternSource.literal (String.ofList ('/'::cs ++ ['/']))
    guard (s.pattern = left.pattern ∧ s.flags = left.flags)
    interpolation right rest
  | _ => none

theorem split_pair (ok : pair xs = some ()) :
    ∃ cs s rest, xs = ['$','{','/'] ++ cs ++ '/'::bytes ".source}" ++ rest ∧
      RegExpPatternSource.literal (String.ofList ('/'::cs ++ ['/'])) = some s ∧
      s.pattern = left.pattern ∧ s.flags = left.flags ∧ interpolation right rest = some () := by
  unfold pair at ok
  split at ok
  · obtain ⟨⟨cs,t⟩,hit,ok⟩ := unpack ok
    revert hit
    cases t with
    | nil => cases ok
    | cons x t =>
      intro hit
      split at ok
      · rename_i raw rest eq
        cases eq
        obtain ⟨s,found,ok⟩ := unpack ok
        obtain ⟨_,valid,last⟩ := unpack ok
        refine ⟨_,_,_,?_,found,(allowed valid).1,(allowed valid).2,last⟩
        rw [RegExpDelimiterScan.separated hit,List.append_assoc]
        rfl
      · cases ok
  · cases ok

def script : Reader Program := fun ts => do
  let (a,t) ← test "a" ts
  let (b,t) ← test "b" t
  let (c,t) ← test "c" t
  let (d,t) ← test "d" t
  let (xs,t) ← template (← take [.word "var",.word "e",.eq] t)
  pair xs
  let t ← take [.word "e",.comma,.str expected] (← assertion (← take [.semi] t))
  pure (⟨a,b,c,d⟩,← message t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

end JsProof.Test262.TemplateDisplay

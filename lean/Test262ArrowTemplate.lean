import Test262ArrowTemplateRead

/-!
An implementation-defined rendering diagnostic. There is deliberately
no universal success claim for the six source-level comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

theorem alternative_five {p : Program} (ok : ArithmeticPass p)
    {r : Render} (allowed : Allowed r) :
    Allowed (replaceClose r) ∧
      execute p (replaceClose r) = some (.mismatch5 (ascii "[\\x29]"),first) := by
  refine ⟨(replace_close allowed).1,?_⟩
  have same : replaceClose r close = ascii "[\\x29]" := ite_eq_left rfl
  have ne : replaceClose r close ≠ close.pattern := by rw [same]; decide
  rw [stop_fifth ok ne,same]

theorem alternative_six {p : Program} (ok : ArithmeticPass p)
    {r : Render} (allowed : Allowed r) (closeOK : r close = close.pattern) :
    Allowed (replaceArrow r) ∧
      execute p (replaceArrow r) = some (.mismatch6 (ascii "1[=]>"),second) := by
  refine ⟨(replace_arrow allowed).1,?_⟩
  have same : replaceArrow r arrow = ascii "[=]>" := ite_eq_left rfl
  have ne : replaceArrow r arrow ≠ arrow.pattern := by rw [same]; decide
  have untouched := (replace_arrow allowed).2 close (by decide)
  rw [stop_sixth ok (untouched.trans closeOK) ne,same]; rfl

def Universal (p : Program) :=
  ∀ r : Render, Allowed r → ∃ h, execute p r = some (.complete,h)

theorem refuted {p : Program} (ok : ArithmeticPass p) : ¬ Universal p := by
  intro every
  obtain ⟨admissible,failed⟩ := alternative_five ok literal_allowed
  obtain ⟨_,endEq⟩ := every _ admissible
  rw [failed] at endEq
  cases endEq

structure Findings (p : Program) : Prop where
  numbers : ArithmeticPass p
  specified : ∀ r : Render, execute p r = some (suffixResult r)
  criterion : ∀ r h, execute p r = some (.complete,h) ↔ Matching r ∧ h = second
  reads : ∀ r, ∃ a q b s, Query r close initial a q (r close) first ∧
    Query r arrow first b s (r arrow) second ∧ a.id ≠ b.id
  ordinary : Allowed plain ∧ execute p plain = some (.complete,second)
  changedFirst : Allowed (replaceClose plain) ∧
    execute p (replaceClose plain) = some (.mismatch5 (ascii "[\\x29]"),first)
  changedSecond : Allowed (replaceArrow plain) ∧
    execute p (replaceArrow plain) = some (.mismatch6 (ascii "1[=]>"),second)
  notUniversal : ¬ Universal p

theorem findings {p : Program} (ok : ArithmeticPass p) : Findings p := by
  refine ⟨ok,follows ok,?_,fresh_both,
    ⟨literal_allowed,complete_iff.mpr ⟨ok,⟨rfl,rfl⟩,rfl⟩⟩,
    alternative_five ok literal_allowed,alternative_six ok literal_allowed rfl,refuted ok⟩
  intro r h
  exact ⟨fun run => (complete_iff.mp run).2,fun data => complete_iff.mpr ⟨ok,data⟩⟩

def Diagnostic (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Findings p

theorem diagnostic_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,findings (check_iff.mp ok)⟩

theorem replay {caller src} (ok : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ok.numbers⟩

theorem Diagnostic.counterexample {caller src} (ok : Diagnostic caller src) :
    ∃ ts p r value h, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Allowed r ∧ execute p r = some (.mismatch6 value,h) ∧ ¬ Universal p := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨_,_,_,_,_,tokens,parse_iff.mp parsed,ok.changedSecond.1,ok.changedSecond.2,ok.notUniversal⟩

end JsProof.Test262.ArrowTemplate

import Test262TemplateTailDriver

/-!
The helper is a separate authenticated Script, restricted to a single var declaration and a fixed iteration count. The caller requires the exact recursive expression, the return line restriction and empty template components.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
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
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

def lex := TemplateCache.lex

def count : Nat := 100000

def iterations (ts : Tokens) : Option Nat := do
  let (n,t) ← numberToken (← take [.word "var",.word "$MAX_ITERATIONS",.eq] ts)
  let [] ← take [.semi] t | none
  pure n

def helper (src : String) : Option Nat :=
  match lex src with
  | .error _ => none
  | .ok ts => iterations ts

def Helper (src : String) :=
  ∃ ts, lex src = .ok ts ∧ iterations ts = some count

theorem helper_iff : helper src = some count ↔ Helper src := by
  constructor
  · intro ok
    unfold helper at ok
    cases seen : lex src with
    | error => rw [seen] at ok; cases ok
    | ok ts => rw [seen] at ok; exact ⟨ts,seen,ok⟩
  · rintro ⟨ts,seen,parsed⟩
    rw [helper,seen]; exact parsed

namespace Read

def factory : Reader Program
  | ⟨.word "function",_⟩::⟨.word "getF",_⟩::t => do
    let t ← AsyncFromSync.start "return" (← take [.lp,.rp,.lc] t)
    pure (.factory,← take [.word "f",.semi,.rc] t)
  | t => some (.member,t)

def tag : Program → Tokens → Option Tokens
  | .member => take [.word "f"]
  | .factory => take [.word "getF",.lp,.rp]

def operand : Reader Unit := fun ts => do
  pure ((),← take [.word "n",.minus,.number 1] ts)

def script : Reader Program := fun ts => do
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.word "var",.word "finished",.eq,
    .word "false",.semi] ts
  let (p,t) ← factory t
  let t ← take [.word "function",.word "f",.lp,.word "_",.comma,.word "n",.rp,.lc,
    .word "if",.lp,.word "n",.same,.number 0,.rp,.lc,.word "finished",.eq,.word "true",
    .semi,.word "return",.semi,.rc] t
  let t ← tag p (← AsyncFromSync.start "return" t)
  let (⟨a,[((),b)]⟩,t) ← TemplateValues.Read.literal operand t | none
  guard (a = Segment.empty ∧ b = Segment.empty)
  let t ← take [.semi,.rc,.word "f",.lp,.word "null",.comma,.word "$MAX_ITERATIONS",
    .rp,.semi] t
  let t ← AsyncFromSync.start "return" t
  pure (p,← take [.word "finished",.semi,.rc,.lp,.rp,.rp,.semi] t)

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

end JsProof.Test262.TemplateTail

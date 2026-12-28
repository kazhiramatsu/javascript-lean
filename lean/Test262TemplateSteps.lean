import Test262TemplateStepsRead

/-!
Only complete Script successes enter the ordinary templateSteps profile.
Spelling-sensitive RegExp.source cases are handled separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

def check : Program → Bool
  | .division ps => Division.check ps
  | .order p => (Order.execute p).isSome

def Effects : Program → Prop
  | .division ps => Division.Effects ps
  | .order p => ∃ last, Order.Observed p last

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  cases p with
  | division ps => exact Division.check_iff ps
  | order p =>
    constructor
    · intro ok
      cases hit : Order.execute p with
      | none => rw [check,hit] at ok; cases ok
      | some t => exact ⟨_,Order.execute_iff.mp hit⟩
    · rintro ⟨last,ok⟩
      rw [check,Order.execute_iff.mpr ok]; rfl

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




theorem Pass.source {caller src} (ok : Pass caller src) :
    ∃ header body ts p, src = script caller (header ++ body) ∧ headerOK header = true ∧
      TemplateValues.Scanner.Scanned [] false (bytes body) ts ∧
      Read.script ts = some (p,[]) ∧ Effects p := by
  obtain ⟨ts,p,⟨header,body,text,clean,tokens⟩,parsed,observed⟩ := ok
  exact ⟨_,_,_,_,text,clean,TemplateValues.scanned tokens,parse_iff.mp parsed,observed⟩

end JsProof.Test262.TemplateSteps

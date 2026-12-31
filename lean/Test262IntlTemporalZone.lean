import Test262IntlTemporalZoneRun
import Test262Reflexivity
import Test262Source

/-!
Bind the observed controls and every result to the same source. Parts
and plain text have different harness requirements. The pattern parameter
ranges over all permitted spacing and range separators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

def verify (parts : Bool) (p : Program) :=
  decide (parts = p.form.parts) &&
  decide (p.assertions = (schedule p.form.range).map (actual p.form codes))

structure Passed (parts : Bool) (p : Program) : Prop where
  helper : parts = p.form.parts
  calls : p.assertions.length = if p.form.range then 5 else 7
  sample : Intl.DatePrimitive.millis early = 0 ∧ Intl.DatePrimitive.millis late = 86400 ∧
    Intl.DatePrimitive.millis start = 1*86400*1000 ∧
    Intl.DatePrimitive.millis finish = 366*86400*1000
  measured : ∀ g, Readable p.form.range (shortTime g p.form.range) ∧
    (p.form.range = true → Readable true (shortDate g)) ∧
    observed g p.form.range = some (selectedGaps g p.form.range)
  all : ∀ g, Trace p.form g (schedule p.form.range) p.assertions

theorem verified {p : Program} {parts : Bool} (yes : verify parts p = true) : Passed parts p := by
  have both := Bool.and_eq_true _ _ |>.mp yes
  have values := of_decide_eq_true both.2
  refine ⟨of_decide_eq_true both.1,?_,endpoints,fun g => controls g p.form.range,?_⟩
  · rw [values,List.length_map,scheduled]
  · rw [values]; exact fun g => trace p.form g _

def Pass (parts : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed parts p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {parts : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify parts p = true) (mode : Bool) : Pass parts mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlTemporalZone

import Test262IntlConstructionSyntax
import ObjectIntlBareTag

/-!
The source ends in a constructor call. Its path and historical metadata
are not evidence of a supportedLocalesOf call. Keep the installed key
and actual language tag as independent parsed values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTaintedIndex
open Values Objects


open Intl (Service)
open PromiseMethod (take)
open IntlConstruction.Read (service)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Program where
  key : Text
  which : Service
  tag : Text
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ⟨.str k,_⟩::t ← take [.word "taintDataProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma] ts | none
  let (s,t) ← service (← take [.rp,.semi,.word "new"] t)
  let [⟨.lp,_⟩,⟨.str tag,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] := t | none
  return ⟨k,s,tag⟩

def targeted : Service → Bool
  | .collator | .dateTime | .number | .plural => true
  | _ => false

def matchesProgram (p : Program) :=
  decide (Key.string p.key = Assign.indexKey 1) &&
    decide (p.tag = Intl.BareTag.und) && targeted p.which
end JsProof.Test262.IntlTaintedIndex

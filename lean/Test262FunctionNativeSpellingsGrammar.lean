import Test262FunctionNativeSpellingsLookup

/-! §20.2.3.5. Only a finite subgrammar is needed for these witnesses.
The binding initializer in .template is a no-substitution template, so
its right parenthesis is data. The accessor prefix is optional under
§10.2.9. The host choice can vary with each individual subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

open AsyncRendering (Parameters)

inductive Head : Text → Prop where
  | anonymous : Head []
  | array : Head (ascii "Array")
  | objectText : Head (ascii "toString")
  | decode : Head (ascii "decodeURI")
  | sine : Head (ascii "asin")
  | blink : Head (ascii "blink")
  | computed : Head (ascii "[Symbol.split]")
  | flags : Head (ascii "flags")
  | readFlags : Head (ascii "get flags")
  | parent : Head (ascii "__proto__")
  | readParent : Head (ascii "get __proto__")
  | writeParent : Head (ascii "set __proto__")

def source (label : Text) (args : Parameters) :=
  ascii "function " ++ label ++ [40] ++ args.print ++ ascii ") { [native code] }"

def display (t : Target) (included : Bool) (args : Parameters) :=
  source ((t.initial included).getD []) args

def Permitted (initial : Option Text) (s : Text) :=
  ∃ label args, Head label ∧ (initial = none ∨ initial = some label) ∧ s = source label args

theorem admissible (t : Target) (a : Bool) (ps : Parameters) :
    Permitted (t.initial a) (display t a ps) := by
  refine ⟨(t.initial a).getD [],ps,?_,?_,rfl⟩
  · cases t <;> cases a <;> constructor
  · cases t.initial a with
    | none => exact .inl rfl
    | some => exact .inr rfl

theorem anonymous_agrees (b : Bool) (ps : Parameters) :
    AsyncRendering.Permitted none (display .anonymous b ps) := by
  cases b <;> exact ⟨⟨.absent,ps⟩,rfl,.inl rfl⟩

end JsProof.Test262.FunctionNativeSpellings

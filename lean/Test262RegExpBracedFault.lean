import Test262RegExpBracedValues
import Test262StringBracedLex

/-! Malformed direct-eval literals fail during parsing. Restrict the
payload, preserve the enclosing class and require rejection at the
Unicode escape itself, independently of matcher execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

structure Fault where
  box : Bool
  code : StringBraced.Fault
  deriving Lean.ToExpr

def allowedChar (c : Char) : Bool :=
  StringBraced.visible c && c != '/' && c != '[' && c != ']'

def Fault.units (x : Fault) : Text :=
  92 :: 117 :: 123 :: (x.code.payload.map Char.toNat ++ if x.code.closed then [125] else [])

def Fault.body (x : Fault) : Text :=
  if x.box then 91 :: (x.units ++ [93]) else x.units

def Fault.src (x : Fault) : Text := 47 :: (x.body ++ [47,117])

def Fault.fails (x : Fault) :=
  evalName.check RegExpRawUnits.initial.heap && Strings.allowed x.src &&
    x.body.all RegExpRawUnits.safe && x.code.payload.all allowedChar && x.code.invalid &&
    (RegExpIdentifier.point true x.units).isNone &&
    (RegExpCodePoint.term false x.body).isNone

def Fault.SyntaxError (x : Fault) :=
  RegExpRawUnits.Read RegExpRawUnits.initial (.evaluated x.src) ⟨x.body,[117]⟩ ∧
  x.code.payload.all allowedChar = true ∧
  (x.code.closed = true → ∀ cp, ¬StringBraced.CodePoint x.code.payload cp) ∧
  RegExpIdentifier.point true x.units = none ∧ RegExpCodePoint.term false x.body = none

theorem rejected {x : Fault} (ok : x.fails = true) : x.SyntaxError := by
  obtain ⟨lex,grammar⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bad,escape⟩ := Bool.and_eq_true_iff.mp lex
  obtain ⟨chars,input⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨passed,letters⟩ := Bool.and_eq_true_iff.mp chars
  obtain ⟨base,body⟩ := Bool.and_eq_true_iff.mp passed
  obtain ⟨host,room⟩ := Bool.and_eq_true_iff.mp base
  refine ⟨.evaluated (Lookup.read host) (Strings.allowed_iff.mp room)
    ⟨rfl,body,?_,rfl⟩,letters,(StringBraced.invalid input).2.1,?_,?_⟩
  · obtain ⟨box,_⟩ := x
    cases box <;> rfl
  · cases eq : RegExpIdentifier.point true x.units with
    | none => rfl
    | some _ => rw [eq] at escape;cases escape
  · cases eq : RegExpCodePoint.term false x.body with
    | none => rfl
    | some _ => rw [eq] at grammar;cases grammar

end JsProof.Test262.RegExpBraced

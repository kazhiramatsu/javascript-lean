import Test262FunctionNameAssignment
import Test262RegExpReplacementOrigin
import Test262ArraySyntax
import Test262NumberText
import ObjectPrototypeAPI

/-! The observed computed key is a stringification, not an input
pattern. Pin only this original/flags pair and exhibit an alternative
that leaves all matches unchanged but produces a different key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

open RegExpReplacementRendering (compact grouped Pair paired)
open RegExpQuotation (wrap)

def original : Original := ⟨[97],[]⟩

def literal : RegExpContext.Literal :=
  ⟨{body := .basic (.one {parts := [.atom (.literal 97)]}),
    count := 0, global := false, sticky := false, modes := {}},[]⟩

theorem choices : Pair original literal := paired (by rfl')

def rendered (r : Render) := wrap (r original) original.flags

def Spells (r : Render) := r original = [97]
theorem ordinary : Spells compact := rfl
theorem distinct : rendered compact ≠ rendered grouped := by decide

def address : RegExpDisplay.Slots := fun i => if i = 1 ∨ i = 2 then some original else none

theorem reads (r : Render) :
    RegExpDisplay.source 0 address r (.object 1) = .normal (.primitive (.text (r original))) ∧
    RegExpDisplay.source 0 address r (.object 2) = .normal (.primitive (.text (r original))) :=
  ⟨RegExpDisplay.slot (i:=1) (slots:=address) rfl _ _,RegExpDisplay.slot (i:=2) (slots:=address) rfl _ _⟩

theorem four_tenths :
    Decimal.Rounded false 4 10 (ArrayScripts.tenths false 0 4) :=
  ArrayScripts.tenths_rounded false 0 4

theorem fractional :
    NumberText.render (ArrayScripts.tenths false 0 4) = some [48,46,52] := by rfl'

theorem integer : NumberText.render (.ofNat 5) = some [53] := by rfl'

end JsProof.Test262.FunctionNameProperty

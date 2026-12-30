import ObjectIntlDigitsLiteral
import ObjectIntlCanonicalTag

/-!
A valid locale and a primitive digit option. ResolveLocale can choose any supported fallback. The decimal defaults are applied after reading the ordinary option object. No assumption about Thai locale support enters the equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ArrayNumber
set_option exponentiation.threshold 4096
open Values (Text Number)
open Options (ascii field)

def tag := ascii "th-u-nu-thai"
def digits : Digits.Input := {low:=some (.ofNat 3)}
def rounded : Digits.Parts := ⟨some ⟨3,3⟩,none,1,.auto⟩
def options := Digits.Access.literal [("minimumFractionDigits",.primitive (.number (.ofNat 3)))]
def args : List Value := [.primitive (.text tag),.object 3]
def n : Value := .primitive (.number (.ofNat 0))

theorem valid : Canonical.Admitted tag tag :=
  Canonical.accepted (by rfl)

theorem read : Digits.Access.Read options digits :=
  Digits.Access.interpreted rfl

theorem concrete : Digits.check digits .decimal = .ok rounded := by rfl

def Reads (h : Heap Unit) := ∀ call, Digits.Access.Walk call h 3 options (Options.names .number)

theorem optionOrder {h : Heap Unit} (root : h.node 0 = some {}) (bag : h.node 3 = some options) :
    Reads h := fun call => Digits.Access.walk call root bag (Digits.Access.plain _) _

end JsProof.Objects.Intl.ArrayNumber

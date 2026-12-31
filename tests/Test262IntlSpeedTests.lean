import Test262IntlSpeed

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSpeed.Tests
open Values
open Objects.Intl.Sign (Site Parts)
open Objects.Intl.Speed
open Objects.Intl.Options (ascii)

def columns (f : Width → α) : Table α := ⟨f .short,f .narrow,f .long⟩
def strings (site : Site) (xs : List Sample) : Program :=
  .string site (xs.map fun x => (x,columns fun w => rendered site .speed w x {}))
def partsTable (site : Site) (label : Site) : Program :=
  .parts site (inputs.map fun x => (x,columns fun w => parts label .speed w x {}))

example : verify .string (strings .de inputs) = true := by kernel_rfl
example : verify .string (strings .ko inputs.reverse) = false := by kernel_rfl
example : verify .parts (partsTable .ko .en) = false := by kernel_rfl
example : verify .parts (partsTable .ko .ko) = true := by kernel_rfl
example : verify .string (strings .ja inputs) = false := by kernel_rfl
example : verify .meter (.meter inputs) = true := by kernel_rfl
example : verify .meter (.meter (.zero :: inputs.tail)) = false := by kernel_rfl
example : rendered .ko .speed .long .minusSmall {} =
    "시속 -0.001킬로미터".toList.map Char.toNat := by kernel_rfl
example : rendered .de .speed .long .minusZero {} = ascii "-0 Kilometer pro Stunde" := by kernel_rfl
example : rendered .en .speed .narrow .small {} = ascii "0.001km/h" := by kernel_rfl

def readRecord (s : String) := match lexAll s with
  | .ok ts => (Read.output ts).any fun (row : Parts × Tokens) => row.2.isEmpty
  | _ => false

def readMap (s : String) := match lexAll s with
  | .ok ts => (Read.arrow "map" "value" ts).any List.isEmpty
  | _ => false

example : readRecord "[{\"type\":\"unit\",\"value\":\"Ω\"}]" = true := by kernel_rfl
example : readRecord "[{\"type\":\"unit\",\"type\":\"X\"}]" = false := by kernel_rfl
example : readMap "assert.sameValue(result.map(({value}) /**/ => value" = true := by kernel_rfl
example : readMap "assert.sameValue(result.map(({value}) /*\n*/ => value" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Speed.created
#print axioms JsProof.Objects.Intl.Speed.meter
#print axioms JsProof.Test262.IntlSpeed.passBoth
end JsProof.Test262.IntlSpeed.Tests

import Test262Reflexivity
import Test262IntlListRender

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlListRender.Checks
open Objects Values

open Intl.Options (ascii)

def words : Trial := ⟨[ascii "elm",ascii "pine"],.text (ascii "elm and pine")⟩
def forest (site : Profile) : Program :=
  ⟨site,.format,[words],ascii "XYZ",.text (ascii "X, Y, and Z")⟩

example : verify (forest .en) = true := by kernel_rfl
example : verify (forest .disjunction) = false := by kernel_rfl
example : verify {forest .en with final:=.text (ascii "X, Y and Z")} = false := by kernel_rfl
example : check .corto .format [ascii "x",ascii "z"] (.text (ascii "x y z")) = true :=
  by kernel_rfl
example : check .corto .format [ascii "x",ascii "z",ascii "j"] (.text (ascii "x, z, j")) = true :=
  by kernel_rfl
example : check .en .parts [ascii "apple"] (.parts [(ascii "element",ascii "apple")]) = true :=
  by kernel_rfl
example : check .en .parts [ascii "apple"] (.parts [(ascii "literal",ascii "apple")]) = false :=
  by kernel_rfl
example : check .en .parts [] (.parts []) = true := by kernel_rfl
example : check .en .format (List.replicate 9 [97]) (.text []) = false := by kernel_rfl
example : Strings.Iteration.split [0xd834,0xdd1e,0xd834] =
    [[0xd834,0xdd1e],[0xd834]] := rfl

example : Read.attached .increment [⟨.increment,true⟩] = none := rfl
example : Read.attached .arrow [⟨.arrow,true⟩] = none := rfl
example : Read.attached .lc [⟨.lc,true⟩] = none := rfl
example : Read.asi [⟨.word "item",false⟩] = none := rfl
example : Read.asi [⟨.word "item",true⟩] = some [⟨.word "item",true⟩] := rfl
example : (Read.matchesAt (bytes "${other}: length`") "length").isSome = false := by kernel_rfl

#print axioms JsProof.Test262.IntlListRender.passBoth
end JsProof.Test262.IntlListRender.Checks

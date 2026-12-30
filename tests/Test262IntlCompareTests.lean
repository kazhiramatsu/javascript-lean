import Test262IntlCompare

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace JsProof.Test262.IntlCompare.Checks
open Objects Values
open Intl.Compare (text Comparator run resolved Same)
open Intl.Options (ascii)

example : Same ops (scene false []) [0xd800,0,0xdfff] :=
  Intl.Compare.same rfl _ _
example : Same ops (scene true []) [] := Intl.Compare.same rfl _ _
example : Iterated false := iterated _
example : Iterated true := iterated _
example : finish false .object .num [] = [.user,.fallback,.user] := rfl
example : finish true .num .object [] = [.user,.fallback,.user] := rfl
example : finish true .object .num [] = [] := rfl

def collapsed : Comparator := fun _ _ => .posZero
example : ¬ Separates collapsed := fun bad => Bool.noConfusion (bad .flag .num)
example : run ops (scene false []) .undef [.object 1] (resolved collapsed) =
    some (.typeError,scene false []) := Intl.Compare.nullish rfl _ _

def throwsOps : Strings.Ops Trace :=
  {ops with conversion:={ops.conversion with
    call:=fun h _ _ _ => some (.throwValue (.object 9),append h .user)}}

example (next : Intl.Compare.Next Trace Number) :
    run throwsOps (scene false []) (.object 1) [.object 1] next =
      some (.throwValue (.object 9),scene false [.user]) :=
  Intl.Compare.left_throw rfl rfl _ next

example (next : Intl.Compare.Next Trace Number) :
    run throwsOps (scene false []) (text [48]) [.object 1] next =
      some (.throwValue (.object 9),scene false [.user]) :=
  Intl.Compare.right_throw (a:=[48]) (t:=scene false []) rfl rfl rfl next

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (declaration false "thatValues" t).any List.isEmpty
  | _ => false

def line (sep : String) :=
  "var thatValues=[true,5,'hello',{toString:function(){return" ++ sep ++ "'good bye';}}];"

example : accepts (line "/*ok*/") = true := by kernel_rfl
example : accepts (line "/*\n*/") = false := by kernel_rfl
example : check [] = false := by rfl
example : check [[0x110000]] = false := by rfl

end JsProof.Test262.IntlCompare.Checks

#print axioms JsProof.Test262.IntlCompare.passBoth
#print axioms JsProof.Test262.IntlCompare.verified
#print axioms JsProof.Objects.Intl.Compare.omitted
#print axioms JsProof.Objects.Intl.Compare.left_throw
#print axioms JsProof.Objects.Intl.Compare.right_throw

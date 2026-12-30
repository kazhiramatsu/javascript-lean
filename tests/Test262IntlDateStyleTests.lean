import Test262Reflexivity
import Test262IntlDateStyle

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateStyle.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateStyle
open Intl.DateConflict (Input)
def item (k : Field) (x : Source) (e : Option Input) : Program := ⟨k,[⟨x,e⟩]⟩
def numeric (v : Text) (n : Nat) :=
  verify .pattern (item .digits (.text v) (some (.number n)))

example : verify .direct (item .date (.fallback (ascii "long")) (some (.string (ascii "long")))) = true :=
  by kernel_rfl
example : verify .direct (item .time (.method (ascii "full")) (some (.string (ascii "full")))) = true :=
  by kernel_rfl
example : verify .pattern (item .time .missing none) = false := by kernel_rfl
example : verify .direct (item .period .missing none) = false := by kernel_rfl
example : verify .pattern (item .period .missing none) = true := by kernel_rfl
example : verify .pattern (item .zone (.text (ascii "shortGeneric")) (some (.string (ascii "shortGeneric")))) = true :=
  by kernel_rfl
example : verify .pattern (item .digits (.method [51]) (some (.number 3))) = true := by kernel_rfl
example : numeric (ascii "2.9") 2 = true := by kernel_rfl
example : numeric (ascii "2.9") 3 = false := by kernel_rfl
example : numeric (ascii "1.00001") 1 = true := by kernel_rfl
example : calls (.method [51]) .number = [.inherited,.string] := rfl

def parsed (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.row ts).any fun x => x.2.isEmpty && check .digits x.1
  | _ => false
example : parsed "[2.9,2]" = true := by kernel_rfl
example : parsed "[2 .9,2]" = false := by kernel_rfl
example : parsed "[{toString(){return '2';}},2]" = true := by kernel_rfl
example : parsed "[{toString(){return/*\n*/'2';}},2]" = false := by kernel_rfl

-- A pattern may lack dayPeriod. The matching hypothesis cannot be dropped.
example : selectedSlot (fun _ => {}) .period (some (.string (ascii "long"))) ≠
    some (.string (ascii "long")) := no_promised_period rfl

#print axioms JsProof.Objects.Intl.DateStyle.processed
#print axioms JsProof.Objects.Intl.DateStyle.returns
#print axioms JsProof.Objects.Intl.DateStyle.no_promised_period
#print axioms JsProof.Test262.IntlDateStyle.passBoth
end JsProof.Test262.IntlDateStyle.Checks

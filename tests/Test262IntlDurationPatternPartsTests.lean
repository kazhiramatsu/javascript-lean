import Test262Reflexivity
import Test262IntlDurationPatternParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationPatternParts.Checks
open Objects Values

open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)

def model : DisplayPart := ⟨ascii "sign",ascii "minus",some (ascii "hour")⟩
def separator := literal (ascii "::")
def phantom : DisplayPart := ⟨[],[],some []⟩

example : (Rows.checks true [separator,model]).length = 8 := by kernel_rfl
example : (Rows.checks false [separator,model]).length = 10 := by kernel_rfl
example : Rows.condition true phantom = false := by kernel_rfl
example : Rows.condition false phantom = true := by kernel_rfl
example : (Rows.record separator).own (Intl.Options.field "unit") = none := by kernel_rfl
example : (Rows.record model).own (Intl.Options.field "unit") =
    some (.fresh (.primitive (.text (ascii "hour")))) := by kernel_rfl

example (h : Heap Unit) (root : h.node 0 = some {}) :
    Rows.Compared true h [separator,model] [separator,model] :=
  Rows.compared true rfl root (by decide)

example (heap : Heap Unit) : ¬Rows.Compared false heap [separator] [model] := by
  intro h;have t := h.equal;cases t

example : verify ⟨true,⟨some .digital,false,[(.minutes,3),(.seconds,7),(.microseconds,892)]⟩⟩ =
    true := by kernel_rfl
example : verify ⟨false,⟨none,true,[(.hours,0),(.seconds,-30)]⟩⟩ = true := by kernel_rfl
example : verify ⟨true,⟨some .short,false,[(.years,-7),(.days,1)]⟩⟩ = false := by kernel_rfl
example : verify ⟨false,⟨some .digital,false,[(.nanoseconds,-2)]⟩⟩ = false := by kernel_rfl

def accepted (s : String) :=
  match lexAll s with
  | .ok t => Read.generator t = some []
  | _ => False

def zipped (sep : String) :=
  "function * zip (a,b){for(let i=0;i<a.length;++i){yield" ++ sep ++ "[i,a[i],b[i]];}}"

example : accepted (zipped "/* ok */") := by rfl
example : ¬accepted (zipped "/*\n*/") := by intro h;cases h
example : ¬accepted (zipped "*") := by intro h;cases h

#print axioms JsProof.Test262.IntlDurationPatternParts.passBoth
end JsProof.Test262.IntlDurationPatternParts.Checks

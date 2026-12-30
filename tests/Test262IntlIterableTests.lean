import Test262Reflexivity
import Test262IntlIterable
import Test262SymbolIdentity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlIterable.Checks
open Objects Values

example : symbol = Symbols.Constant.iterator.id := rfl

def invalid (asserted : Nat) : Body :=
  .series ⟨some asserted,some (2,.invalid 8),5⟩
def getter : Body := .series ⟨none,some (1,.throwValue),2⟩
def failedNext : Body := .series ⟨none,some (2,.throwNext),4⟩
def plain : Body := .series ⟨none,none,3⟩
def done (b : Body) := (consume b 8).map fun p => p.2.extra.events

example : done (invalid 2) = some [.opened,.produced 1,.produced 2,.closed 2] := by kernel_rfl
example : done getter = some [.opened,.produced 1,.accessed 9,.raised 10] := by kernel_rfl
example : done failedNext = some [.opened,.produced 1,.produced 2,.raised 10] := by kernel_rfl
example : done .acquireFailure = some [.opened,.raised 9] := by kernel_rfl
example : (consume plain 2).isNone = true := by kernel_rfl

example : Passed false (.observe .parts plain ⟨.success,some 3,false⟩) := verified (by kernel_rfl)
example : Passed false (.observe .format (invalid 2) ⟨.type,some 2,true⟩) := verified (by kernel_rfl)
example : verify false (.observe .format (invalid 3) ⟨.type,some 2,true⟩) = false := by kernel_rfl
example : verify false (.observe .parts getter ⟨.custom,some 1,false⟩) = true := by kernel_rfl
example : verify false (.observe .parts getter ⟨.type,some 1,false⟩) = false := by kernel_rfl
example : verify false (.observe .format failedNext ⟨.custom,some 3,false⟩) = false := by kernel_rfl
example : verify false (.empty .parts) = false := by kernel_rfl
example : verify true (.empty .parts) = true := by kernel_rfl

def accepts (op result : String) : Bool :=
  let code := "let lf=new Intl.ListFormat();let iter={[Symbol.iterator](){return this;},count:0,"++
    "next(){this.count"++op++"if(this.count<2){return {done:false,value:String(this.count)};}"++
    "return {done:true}}};lf.format(iter);assert.sameValue(iter.count,"++result++");"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify false p
    | none => false
  | _ => false

example : accepts "++;" "2" = true := by kernel_rfl
example : accepts "++\n" "2" = true := by kernel_rfl
example : accepts "++ " "2" = false := by kernel_rfl
example : accepts "\n++;" "2" = false := by kernel_rfl
example : accepts "++;" "1" = false := by kernel_rfl

def rejection (eq : String) : Bool :=
  let code := "function CustomError(){}let lf=new Intl.ListFormat();"++
    "let iter={[Symbol.iterator](){return this;},count:0,next(){this.count++;"++
    "if(this.count"++eq++"1){return {done:false,get value(){throw new CustomError()}};}"++
    "if(this.count<2){return {done:false,value:String(this.count)};}return {done:true}}};"++
    "assert.throws(CustomError,()=>{lf.formatToParts(iter)});assert.sameValue(iter.count,1);"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify false p
    | none => false
  | _ => false

example : rejection "==" = true := by kernel_rfl
example : rejection "= =" = false := by kernel_rfl
example : rejection "== 2+" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.StringList.scan_iff
#print axioms JsProof.Objects.Intl.StringList.not_string
#print axioms JsProof.Objects.Intl.ListParts.completion
#print axioms JsProof.Test262.IntlIterable.updated
#print axioms JsProof.Test262.IntlIterable.closeChecked
#print axioms JsProof.Test262.IntlIterable.passBoth
end JsProof.Test262.IntlIterable.Checks

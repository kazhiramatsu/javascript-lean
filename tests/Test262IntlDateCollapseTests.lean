import Test262IntlDateCollapse

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateCollapse.Checks
open Objects Values


open Intl.DateCollapse
def origin (ms : Int) : Dates.Parts := ⟨1970,0,1,0,0,0,ms⟩
def noBreak : Policy := ⟨fun _ => false,false,none,fun _ => []⟩
def always : Policy := ⟨fun _ => true,true,none,fun _ => []⟩
def throughMinute : Policy := ⟨fun f => decide (f = .minute),false,none,fun _ => []⟩

example : stamp (origin 713) = some 713 := by rfl
example : stamp (origin 1000) = none := by rfl
example : verify ⟨true,origin 710,origin 711,origin 712⟩ = true := by rfl
example : verify ⟨false,origin 711,origin 712,{origin 712 with second:=1}⟩ = false := by rfl
example : collapses noBreak (origin 711) (origin 712) = false := by rfl
example : collapses always (origin 711) (origin 712) = false := by rfl
example : collapses throughMinute (origin 711) (origin 712) = true := by rfl
example : collapses {always with digits:=some 2} (origin 711) (origin 712) = true := by rfl
example : collapses {always with digits:=some 2} (origin 719) (origin 720) = false := by rfl

def fallback : Data :=
  ⟨noBreak,fun _ => [⟨.literal,[65]⟩],fun _ => by decide,
    fun _ _ => [⟨⟨.literal,[65]⟩,.startRange⟩,⟨⟨.literal,[45]⟩,.shared⟩,
      ⟨⟨.literal,[65]⟩,.endRange⟩]⟩

example : ¬allowed fallback (origin 711) (origin 712) := by
  intro ok
  cases ok (by decide)

example : ¬Match fallback false (origin 711) (origin 712) 711 712 := by
  intro ok
  have text := ok.2.2.2
  change ([65,45,65] : List Nat) = [65] at text
  cases text

def accepted (s : String) :=
  match lexAll s with
  | .ok ts => (trial false false .time ts).any List.isEmpty
  | _ => false

def expression (x : String) :=
  "dtf=new Intl.DateTimeFormat('en',{minute:'numeric',second:'numeric'});" ++
  "assert.sameValue(dtf.formatRange(date1,date2),dtf.format(" ++ x ++
  "),'same output with time options');"

example : accepted (expression "date1") = true := by rfl
example : accepted (expression "date2") = false := by rfl
example : accepted (expression "date1" ++ "date1=0;") = false := by rfl

#print axioms JsProof.Test262.IntlDateCollapse.passBoth
#print axioms JsProof.Objects.Intl.DateCollapse.default_criterion
#print axioms JsProof.Objects.Intl.DateCollapse.would_not_collapse
#print axioms JsProof.Test262.IntlDateCollapse.measured
end JsProof.Test262.IntlDateCollapse.Checks

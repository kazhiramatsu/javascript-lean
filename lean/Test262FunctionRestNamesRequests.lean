import Test262FunctionRestNamesEvalPlan
import ObjectIteratorIndexedDrain

/-! A direct eval in the strict caller inherits strict mode. Each attempt ends at an early binding error before any evaluated function is installed. The next iteration is reached only after both SyntaxError checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

open Iteration

def Name.value (n : Name) : V := .primitive (.text (ascii n.text))

def start (xs : List Name) : Option (Indexed.World Unit) := do
  let obj ← Arrays.literal (some 0) ((xs.map Name.value).map some)
  return Indexed.start ⟨[{},obj],()⟩ 1 .value

def arrayOps : Indexed.Ops Unit := Indexed.plain ⟨0,0⟩

def visit (xs : List Name) : Option (List V) := do
  let (vs,_) ← Indexed.collect arrayOps (xs.length+1) (← start xs)
  return vs

def Traversed (xs : List Name) :=
  ∃ w t, start xs = some w ∧ Indexed.Collected arrayOps w (xs.map Name.value) t

theorem traversed {xs} (ok : visit xs = some (xs.map Name.value)) : Traversed xs := by
  unfold visit at ok
  obtain ⟨w,a,r⟩ := unpack ok
  obtain ⟨⟨vs,t⟩,b,r⟩ := unpack r
  have e : vs = xs.map Name.value := Option.some.inj r
  subst vs
  exact ⟨_,_,a,(Indexed.collected b).1⟩

def SyntaxErrorBeforeBody (k : Form) (n : Name) :=
  lexAll (bake k n.text) = .ok (exactTokens k n) ∧
  Names.violation true n.req = some (reason n) ∧ ¬ Names.Permitted true n.req

def sources : List Name → List String
  | [] => []
  | n::ns => bake .arrow n.text :: bake .ordinary n.text :: sources ns

inductive Caught : List V → List String → Prop
  | done : Caught [] []
  | next {n : Name} {vs ss} : SyntaxErrorBeforeBody .arrow n →
      SyntaxErrorBeforeBody .ordinary n → Caught vs ss →
      Caught (n.value::vs) (bake .arrow n.text :: bake .ordinary n.text :: ss)

theorem caught (ns : List Name) : Caught (ns.map Name.value) (sources ns) := by
  induction ns with
  | nil => exact .done
  | cons n _ ih =>
    exact .next ⟨fixed_spelling _ n,rejected n⟩ ⟨fixed_spelling _ n,rejected n⟩ ih

end JsProof.Test262.FunctionRestNames

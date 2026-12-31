import Test262FunctionNameForIterator

/-! Annex B.3.5. Direct non-strict eval declares the variable in the calling function. Resolve it before evaluating the initializer, then install the fresh function before enumerating the empty object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

def binder := "forInHead"

def place : ScopeEval.Interval := [[],[]]

def activation (v : V) : AsyncNamedScope.Environment V := [none,none,some ⟨v,true,false⟩]
def current : V := .object 1

def afterPut : Heap (AsyncNamedScope.Environment V) :=
  ⟨[{prototype := some 1},{}],activation current⟩

def Initialized (f : Form) :=
  ScopeEval.Instantiated false place binder .caller ∧
  AsyncNamedScope.get (activation .undef) = some .undef ∧
  Created f (FunctionMetadata.ascii binder) ∧
  AsyncNamedScope.assign false current (activation .undef) =
    some (.changed,activation current) ∧
  ForIn.Walk ForIn.still afterPut (ForIn.start 0) [] afterPut ∧
  AsyncNamedScope.get afterPut.extra = some current

theorem initialized (f : Form) : Initialized f := by
  refine ⟨ScopeEval.instantiated false place binder,rfl,created ..,rfl,?_,rfl⟩
  exact ForIn.run_iff.mp ⟨4,by rfl'⟩

def head (t : Tokens) : Option Form := do
  let (f,t) ← form (← take [.word "for",.lp,.word "var",.word binder,.eq] t)
  let [] ← take [.word "in",.lc,.rc,.rp,.lc,.rc] t | none
  return f

def expand (q : Text) (x : Sample) := do
  let body ← source q x.code
  let t ← scanBody body
  head t

def Evaluated (q : Text) (x : Sample) (f : Form) :=
  ∃ template body t, cut q = some template ∧ q = template.expand placeholder ∧
    body = template.expand x.code ∧ scanBody body = some t ∧ head t = some f ∧ Initialized f

theorem expanded {q x f} (ok : expand q x = some f) : Evaluated q x f := by
  obtain ⟨s,get,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,lex,parsed⟩ := Assign.bind_some_iff.mp more
  obtain ⟨template,cut,joins,built⟩ := substituted get
  exact ⟨template,s,t,cut,joins,built,lex,parsed,initialized _⟩

end JsProof.Test262.FunctionNameFor

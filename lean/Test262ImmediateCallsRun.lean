import Test262ImmediateCallsRead

/-!
Script variable creation precedes all calls. Each callee returns a literal, then initialization of the global binding and the strict equality guard observe this result. Anonymous immediate calls get no inferred binding name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ImmediateCalls
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open JsProof.Values (Number)
open TopLevel (varProperty)
open SimpleFormal (Head Created created initial host)

def x := key "x"
def y := key "y"
def z := key "z"
def one := host.put x (varProperty .undef)
def two := one.put y (varProperty .undef)
def three := two.put z (varProperty .undef)
def declared := initial.setNode 4 three

def Declarations (strict : Bool) :=
  GlobalVar.Introduced 4 strict initial x (initial.setNode 4 one) ∧
  GlobalVar.Introduced 4 strict (initial.setNode 4 one) y (initial.setNode 4 two) ∧
  GlobalVar.Introduced 4 strict (initial.setNode 4 two) z declared ∧
  declared.node 4 = some three ∧ three.own (key "f1") = none

theorem declarations (strict : Bool) : Declarations strict :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,rfl,rfl⟩

def allocated (label : Option String) (h : Heap Unit) :=
  ordinary h (label.getD "") 0

def wrote (o : Object) (k : Key) (n : Nat) := o.put k (varProperty (num n))
def leftObject (a : Check) := wrote three x a.actual
def middleObject (a b : Check) := wrote (leftObject a) y b.actual
def rightObject (a b c : Check) := wrote (middleObject a b) z c.actual
def left (a : Check) :=
  (allocated (some "f1") declared).2.setNode 4 (leftObject a)
def middle (a b : Check) :=
  (allocated none (left a)).2.setNode 4 (middleObject a b)
def right (a b c : Check) :=
  (allocated none (middle a b)).2.setNode 4 (rightObject a b c)

/-- Only the exact body return n is admitted. Function completion
unwraps return before initialization of the surrounding var binding. -/
inductive Returns (strict : Bool) (id : Nat) (n : Nat) :
    CallTarget.Frame → V → Prop where
  | literal : Returns strict id n (CallTarget.call 4 strict id .absent []) (num n)

structure Step (strict : Bool) (label : Option String) (q : Check) (h : Heap Unit)
    (o : Object) (k : Key) (id : Nat) (t : Heap Unit) : Prop where
  globalObject : h.node 4 = some o
  legal : (Head.mk label []).Legal strict
  closure : Created ⟨label,[]⟩ "" h (GlobalVar.env o)
  identity : (allocated label h).1 = id
  receiver : (CallTarget.call 4 strict id .absent []).receiver =
    some (if strict then .undef else .object 4)
  target : CallTarget.getNewTarget [some (CallTarget.call 4 strict id .absent [])] = some .undef
  returned : Returns strict id q.actual (CallTarget.call 4 strict id .absent []) (num q.actual)
  assign : GlobalVar.Placed 4 deny strict (allocated label h).2 k (num q.actual) t
  checked : q.Passed

theorem step {strict label q h o k id t}
    (node : h.node 4 = some o)
    (admitted : (Head.mk label []).allowed true = true)
    (identity : (allocated label h).1 = id)
    (place : GlobalVar.place 4 (allocated label h).2 k (num q.actual) = some t)
    (check : q.Passed) : Step strict label q h o k id t := by
  have legal : (Head.mk label []).Legal strict := by
    intro yes
    exact Head.allowed_iff.mp admitted rfl
  exact ⟨node,legal,created ..,identity,rfl,rfl,.literal,GlobalVar.placed _ place _,check⟩

def Finished (a b c : Check) :=
  let t := right a b c
  Get deny t 4 x (.object 4) 1 (.normal (num a.actual),t) ∧
  Get deny t 4 y (.object 4) 1 (.normal (num b.actual),t) ∧
  Get deny t 4 z (.object 4) 1 (.normal (num c.actual),t) ∧
  t.node 4 = some (rightObject a b c) ∧
  (rightObject a b c).own (key "f1") = none

structure Effects (strict : Bool) (p : Program) : Prop where
  setup : Declarations strict
  first : Step strict (some "f1") p.named declared three x 7 (left p.named)
  second : Step strict none p.anon (left p.named) (leftObject p.named) y 9 (middle p.named p.anon)
  third : Step strict none p.wrapped (middle p.named p.anon) (middleObject p.named p.anon)
    z 11 (right p.named p.anon p.wrapped)
  kept : Finished p.named p.anon p.wrapped

def approved (p : Program) := p.named.holds && p.anon.holds && p.wrapped.holds

theorem approved_iff {strict p} : approved p = true ↔ Effects strict p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Check.exact,Check.exact,Check.exact]
  constructor
  · rintro ⟨⟨one,two⟩,three⟩
    exact ⟨declarations _,step rfl rfl rfl rfl one,step rfl rfl rfl rfl two,
      step rfl rfl rfl rfl three,
      get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩
  · exact fun e => ⟨⟨e.first.checked,e.second.checked⟩,e.third.checked⟩

end JsProof.Test262.ImmediateCalls

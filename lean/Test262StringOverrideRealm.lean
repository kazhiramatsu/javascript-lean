import Test262StringHint

/-! A projected function declaration or expression first creates an
ordinary prototype and records the Function.prototype link. Calling
a pristine Function.prototype.toString is left outside this fragment.
It remains callable, so conversion cannot skip it and try valueOf. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride
open Objects
open Objects.Strings
open StringScripts (World State getter proto)
open StringFactory (keys)

def functionPrototype := proto 0 [(Conversion.toStringKey,BoxedBrand.link 37)]

def initial : World :=
  let h := StringCreation.initial.setNode 34 functionPrototype
  {h with nodes := h.nodes ++ [proto 34]}

def functionNode (p : ObjectId) := {(Factory.functionNode keys p) with prototype := some 34}

def declare (h : World) :=
  let (fn,p,t) := Factory.declare keys 0 h
  (fn,p,t.setNode fn (functionNode p))

/-- The two required links alone do not constrain any other object. -/
def Linked (h : World) (fn p : ObjectId) (u : World) :=
  h.node fn = none ∧ fn ≠ p ∧ u.node fn = some (functionNode p) ∧
    u.node p = some (Factory.prototypeNode keys 0 fn) ∧
    Factory.Read getter keys u fn p u ∧
    Get getter u p keys.constructor (.object p) 3 (.normal (.object fn),u)

/-- A declaration makes the links and preserves the rest of the heap
    through the same paired allocation used by the evaluator. -/
def Declared (h : World) (fn p : ObjectId) (u : World) :=
  Linked h fn p u ∧ declare h = (fn,p,u)

theorem declared (ok : declare h = (fn,p,u)) : Declared h fn p u := by
  refine ⟨?_,ok⟩
  rw [declare] at ok
  cases run : Factory.declare keys 0 h with
  | mk i pair =>
    obtain ⟨j,t⟩ := pair
    rw [run] at ok
    cases ok
    obtain ⟨fresh,diff,f,g⟩ := Factory.linked run
    have method := Heap.node_setNode f (functionNode p)
    have parent := (Heap.node_setNode_other t (Ne.symm diff) (functionNode p)).trans g
    refine ⟨fresh,diff,method,parent,?_,?_⟩
    · exact ⟨_,.own method (Object.own_put {prototype := some 34} keys.prototype
          (.data (.object p) true false false)),.data⟩
    · exact ⟨_,.own parent (Object.own_put {prototype := some 0} keys.constructor
          (.data (.object fn) true false true)),.data⟩

def callable (fs : StringSplitOrder.Methods) (h : World) (fn : Objects.Value) :=
  decide (fn = .object 37) || (StringSplitOrder.ops fs).conversion.callable h fn

def call (fs : StringSplitOrder.Methods) (h : World) (fn r : Objects.Value)
    (args : List Objects.Value) :=
  if fn = .object 37 then none else StringSplitOrder.call fs h fn r args

def realm (f : StringCoercion.Frame) : Creation.Realm State :=
  {StringHint.realm f with
    ops.conversion.callable := callable f.methods
    ops.conversion.call := call f.methods}

theorem pristine (fs : StringSplitOrder.Methods) (h : World) (r : Objects.Value) :
    callable fs h (.object 37) = true ∧ call fs h (.object 37) r [] = none := ⟨rfl,rfl⟩

theorem replacement (registered : StringSplitOrder.find fs fn = some body) (distinct : fn ≠ .object 37)
    (h : World) (r : Objects.Value) :
    callable fs h fn = true ∧ call fs h fn r [] = some (StringSplitOrder.invoke h body) := by
  have present := StringSplitOrder.called registered h r []
  rw [callable,call,ite_eq_right distinct,present.1]
  exact ⟨Bool.or_true _,present.2⟩

end JsProof.Test262.StringOverride

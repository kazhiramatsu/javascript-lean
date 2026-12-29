import Test262GlobalPrimitiveFixed

/-!
A fresh Script var declaration creates a writable enumerable non-configurable cell before evaluating its initializer. Retain the exact assignment order of a chain, an alias of global this, and the global property created only by non-strict direct eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)

inductive Variable where
  | desc
  | prop
  | global
  | missing
  | fresh
  | evalVar
  deriving DecidableEq, Lean.ToExpr

def Variable.word : Variable → String
  | .desc => "desc"
  | .prop => "prop"
  | .global => "global"
  | .missing => "nosuchproperty"
  | .fresh => "newProperty"
  | .evalVar => "x"

def Variable.key (y : Variable) := varKey y.word

theorem apart (x : Name) (y : Variable) : x.key ≠ y.key := by
  cases x <;> cases y <;> decide +kernel

def holder (x : Name) (y : Variable) (configurable : Bool) :=
  (locked x).put y.key (.data .undef true true configurable)

def declare (x : Name) (y : Variable) (configurable : Bool := false) : Store :=
  GlobalVisibility.ObjectAt (holder x y configurable)

theorem declare_fresh (x : Name) (y : Variable) :
    (locked x).own y.key = none :=
  Object.own_put_other _ (Ne.symm (apart x y)) _

theorem script_var (x : Name) (y : Variable) (strict : Bool) :
    TopLevel.Env.declare ⟨locked x,[]⟩ (.script strict) y.key .variable =
      some ⟨holder x y false,[]⟩ := by
  unfold TopLevel.Env.declare
  rw [declare_fresh]
  rfl

theorem declared_fixed (x : Name) (y : Variable) (cfg : Bool) : Fixed x (declare x y cfg) 0 :=
  ⟨holder x y cfg,rfl,(Object.own_put_other _ (apart x y) _).trans (Object.own_put _ _ _)⟩

theorem initial_var (x : Name) (y : Variable) (cfg : Bool) (call : Calls (Option Text)) :
    Get call (declare x y cfg) 0 y.key (.object 0) 1 (.normal .undef,declare x y cfg) :=
  ⟨_,.own (o:=holder x y cfg) rfl (Object.own_put _ _ _),.data⟩

def setVar (x : Name) (y : Variable) (v : V) (h : Store) : Store :=
  h.setNode 0 ((holder x y false).put y.key (.data v true true false))

def Committed (x : Name) (y : Variable) (v : V) (h t : Store) :=
  Fixed x t 0 ∧ ∀ call,
    Set call h 0 y.key v (.object 0) 1 (.normal true,t) ∧
    Get call t 0 y.key (.object 0) 1 (.normal v,t)

theorem stored {x : Name} {y : Variable} {h : Store}
    (node : h.node 0 = some (holder x y false)) (v : V) :
    Committed x y v h (setVar x y v h) := by
  let o := (holder x y false).put y.key (.data v true true false)
  have next : (setVar x y v h).node 0 = some o := Heap.node_setNode node _
  have old : (holder x y false).own y.key = some (.data .undef true true false) := Object.own_put _ _ _
  refine ⟨⟨o,next,?_⟩,?_⟩
  · exact (Object.own_put_other _ (apart x y) _).trans
      ((Object.own_put_other _ (apart x y) _).trans (Object.own_put _ _ _))
  · intro call
    exact ⟨⟨_,.own node old,.data (.replace node old)⟩,⟨_,.own next (Object.own_put _ _ _),.data⟩⟩

theorem chain (v : V) (x : Name) (call : Calls (Option Text)) :
    let h := declare x .fresh
    Assign x h 0 false v call (.normal v,h) ∧
      Committed x .fresh v h (setVar x .fresh v h) :=
  ⟨(declared_fixed _ _ _).assign_iff.mpr rfl,stored rfl _⟩

theorem alias_strict (v : V) (x : Name) (call : Calls (Option Text)) :
    let h := declare x .global
    let t := setVar x .global (.object 0) h
    Committed x .global (.object 0) h t ∧
    Assign x t 0 true v call (.typeError,t) ∧
    Get call t 0 x.key (.object 0) 1 (.normal (.primitive x.value),t) := by
  have step : Committed x .global (.object 0) (declare x .global)
      (setVar x .global (.object 0) (declare x .global)) := stored rfl _
  exact ⟨step,step.1.assign_iff.mpr rfl,step.1.load call⟩

def evalHeap (strict : Bool) :=
  if strict then root .undef else declare .undef .evalVar true

theorem direct_var (strict : Bool) (call : Calls (Option Text)) :
    let h := evalHeap strict
    Fixed .undef h 0 ∧ Get call h 0 Name.undef.key (.object 0) 1 (.normal .undef,h) ∧
    (if strict then ∃ o, h.node 0 = some o ∧ o.own Variable.evalVar.key = none
     else ∃ o, h.node 0 = some o ∧
       o.own Variable.evalVar.key = some (.data .undef true true true)) := by
  cases strict
  · have d := declared_fixed .undef .evalVar true
    exact ⟨d,d.load call,holder _ _ _,rfl,Object.own_put _ _ _⟩
  · have d := root_fixed .undef
    exact ⟨d,d.load call,locked _,rfl,declare_fresh _ _⟩

end JsProof.Test262.GlobalPrimitive

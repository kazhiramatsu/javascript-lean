import Test262ClassInnerNameLayout

/-!
Each construction executes the constructor. The method, getter and setter reuse the captured class binding but receive the distinct new instance at each respective call site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

theorem store_effect {f site h t} (ok : store f site h = some (.normal .undef,t)) :
    captured f = some reference ∧ same f h reference = some () ∧
    ∃ v, read h (key (f.slot site)) v ∧
      GlobalVar.Assigned global deny true h (key (f.slot site)) v reference t := by
  unfold store at ok
  obtain ⟨v,selected,rest⟩ := Assign.bind_some_iff.mp ok
  cases Option.some.inj (selected.symm.trans (captured_value f))
  obtain ⟨⟨⟩,checked,rest⟩ := Assign.bind_some_iff.mp rest
  refine ⟨selected,checked,?_⟩
  obtain ⟨⟨c,u⟩,found,rest⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal old =>
    obtain ⟨t,put,ok⟩ := Assign.bind_some_iff.mp rest
    cases ok
    have assigned := GlobalVar.assigned deny put true
    obtain ⟨o,n,node,slot,_⟩ := assigned
    exact ⟨old,(TopLevel.own_operations deny node _ slot reference).1,
      GlobalVar.assigned deny put true⟩
  | _ => cases rest

def k := key "C2"
def c2 := clear.put k (varProperty reference)
def initialD := start .declaration
def d1 := filled (allocated initialD) c2
def r1 := filled d1 clear
def d2 := filled (allocated r1) c2
def r2 := filled d2 clear
def d3 := filled (allocated r2) c2
def r3 := filled d3 clear
def d4 := filled (allocated r3) c2

def retained (h : Store) :=
  h.node 6 = some full ∧ h.node 11 = some freshObject ∧
  h.node 12 = some freshObject ∧ h.node 13 = some freshObject ∧
  h.node 14 = some freshObject ∧ h.nodes.length = 15

def Declaration (strict : Bool) :=
  ConstructorStep .declaration initialD 11 d1 ∧
  GlobalVar.Assigned global deny strict d1 k reference .undef r1 ∧
  ConstructorStep .declaration r1 12 d2 ∧ MethodStep .declaration d2 12 d2 ∧
  GlobalVar.Assigned global deny strict d2 k reference .undef r2 ∧
  ConstructorStep .declaration r2 13 d3 ∧ GetterStep .declaration d3 13 d3 ∧
  GlobalVar.Assigned global deny strict d3 k reference .undef r3 ∧
  ConstructorStep .declaration r3 14 d4 ∧ SetterStep .declaration d4 14 d4 ∧
  retained d4

theorem declaration (strict : Bool) : Declaration strict :=
  ⟨⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    GlobalVar.assigned _ rfl _,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩,GlobalVar.assigned _ rfl _,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,GlobalVar.assigned _ rfl _,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨set_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def initialE := start .expression
def data1 := expression.put (key "Cc") (varProperty reference)
def data2 := data1.put (key "Cm") (varProperty reference)
def data3 := data2.put (key "Cgx") (varProperty reference)
def data4 := data3.put (key "Csx") (varProperty reference)
def e1 := filled (allocated initialE) data1
def m1 := allocated e1
def e2 := filled m1 data2
def g1 := allocated e2
def e3 := filled g1 data3
def s1 := allocated e3
def e4 := filled s1 data4

def Expression :=
  ConstructorStep .expression initialE 11 e1 ∧
  ConstructorStep .expression e1 12 m1 ∧ MethodStep .expression m1 12 e2 ∧
  ConstructorStep .expression e2 13 g1 ∧ GetterStep .expression g1 13 e3 ∧
  ConstructorStep .expression e3 14 s1 ∧ SetterStep .expression s1 14 e4 ∧
  read e4 (key "Cc") reference ∧ read e4 (key "Cm") reference ∧
  read e4 (key "Cgx") reference ∧ read e4 (key "Csx") reference ∧
  read e4 (key "Cv") reference ∧ retained e4

theorem named : Expression :=
  ⟨⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,
    ⟨rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl⟩,
    ⟨set_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ClassInnerName

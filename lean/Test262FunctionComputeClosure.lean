import Test262FunctionComputeFactorial

/-!
The private self-name is separate from an outer assignment. Function and prototype identities come from ordinary allocation. Only the projected, fresh outer binding is visible to the recursive global reference. The checked result also retains the inline expression's absence from global scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionCompute
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Number Text)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open Compound.ArithmeticNumber (sum product)

namespace Recursive

def Form.name : Form → String
  | .named => "__exp__func"
  | .inline => "f"
  | _ => "__func"

structure Definition where
  heap : Heap Unit
  globals : Object
  closure : Closure

def prepare (strict : Bool) (form : Form) : Definition :=
  let (i,h) := FunctionNew.ordinary FunctionNew.start form.name 1
  let env := if form = .inline then [] else [("__func",Objects.Value.object i)]
  let g : Object := if form = .inline then {} else
    FunctionAlias.Copy.createGlobal (VariableGlobal.store "__func" (.object i)) "fact_of_3" .undef
  ⟨h,g,⟨strict,form,i,env⟩⟩

theorem installed (strict form) :
    let d := prepare strict form
    d.closure = allocated strict form ∧
      d.heap.node d.closure.id = some (FunctionNew.ordinaryFunction form.name 1 4) ∧
      VariableGlobal.value d.globals (.name "__func") =
        (if form = .inline then none else some (.object d.closure.id)) ∧
      VariableGlobal.value d.globals (.name "f") = none ∧
      VariableGlobal.value d.globals (.name "__exp__func") = none := by
  cases form <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def report (d : Definition) (form : Form) (v : V) : Option (List V) := do
  if form = .inline then
    guard ((VariableGlobal.value d.globals (.name "f")).isNone)
    pure [str "undefined",v]
  else
    let g ← VariableGlobal.write d.globals (.name "fact_of_3") v
    pure [← VariableGlobal.value g (.name "fact_of_3")]

def readings (form : Form) (v : V) : List V :=
  if form = .inline then [str "undefined",v] else [v]

theorem observable (strict form v) :
    report (prepare strict form) form v = some (readings form v) := by cases form <;> rfl

def eval (strict : Bool) (form : Form) (depth : Nat) : Option (List V) := do
  guard (exactAt form.stopping depth)
  let d := prepare strict form
  let r ← call d.closure (depth+1) (target form depth)
  report d form (point r.value)

def outcome (form : Form) (depth : Nat) :=
  if exactAt form.stopping depth then
    some (readings form (num (factorial (form.stopping+depth))))
  else none

theorem result (strict form depth) :
    eval strict form depth = outcome form depth := by
  unfold outcome eval
  cases ok : exactAt form.stopping depth with
  | false => rfl
  | true =>
    have hit : call (prepare strict form).closure (depth+1) (target form depth) =
        some (expected form depth) := by
      rw [(installed strict form).1]
      exact (exact_budget strict form ok).mpr (Nat.lt_succ_self _)
    exact repack (enabled rfl) (repack hit (observable strict form _))

theorem trace {strict form depth xs} (h : eval strict form depth = some xs) :
    exactAt form.stopping depth = true ∧
    Returns (prepare strict form).closure (target form depth) (expected form depth) ∧
    xs = readings form (num (factorial (form.stopping+depth))) := by
  rw [result,outcome] at h
  split at h
  next exactness =>
    cases h
    rw [(installed strict form).1]
    exact ⟨exactness,computes strict form exactness,rfl⟩
  · cases h

end Recursive

end JsProof.Test262.FunctionCompute

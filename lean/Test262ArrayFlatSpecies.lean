import Test262ArrayFlatSpeciesExecute

/-!
Whole-script certificates. An accessor or constructor exception must carry
the expected class and state. Destructive descriptor checks inspect the
same object returned by the custom constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

def Custom.run (items : Term) (p : Custom) : Option Memory := do
  let (i,h) ← input initial items
  let t ← ArrayFlat.writeVar h true "called" (num p.getterStart)
  let u ← ArrayFlat.writeVar t true "ctorCalled" (num p.constructorStart)
  let (owner,w) := u.allocate holder
  let g ← setValue w i ArraySpecies.ctorKey (.object owner)
  let out ← (custom p).run g i
  p.check out

def Custom.Completed (items : Term) (p : Custom) (z : Memory) :=
  ∃ i h t u owner w g out, input initial items = some (i,h) ∧
    ArrayFlat.IsWrite h true "called" (num p.getterStart) t ∧
    ArrayFlat.IsWrite t true "ctorCalled" (num p.constructorStart) u ∧
    u.allocate holder = (owner,w) ∧
    Objects.Set IteratorCells.invoke w i ArraySpecies.ctorKey (.object owner) (.object i)
      w.nodes.length (.normal true,g) ∧
    (custom p).Ran g i out ∧ p.Holds out z

theorem custom_ok {items p z} (ok : Custom.run items p = some z) :
    p.Completed items z := by
  obtain ⟨⟨i,h⟩,start,ok⟩ := unpack ok
  obtain ⟨t,first,ok⟩ := unpack ok
  obtain ⟨u,second,ok⟩ := unpack ok
  obtain ⟨g,write,ok⟩ := unpack ok
  obtain ⟨out,call,checked⟩ := unpack ok
  exact ⟨i,h,t,u,_,_,g,out,start,ArrayFlat.written first,ArrayFlat.written second,
    rfl,assigned write,ran call,custom_checked checked⟩

def run : Program → Option Memory
  | .primitive xs last want => resets initial last want xs
  | .getters items want xs => getters items want xs
  | .custom items p => p.run items

def Done (z : Memory) : Program → Prop
  | .primitive xs last want => Resets last want initial xs z
  | .getters items want xs => Getters items want xs z
  | .custom items p => p.Completed items z

def verify (f : Flavor) (p : Program) := decide (p.flavor = f) && (run p).isSome

def Passed (f : Flavor) (p : Program) :=
  p.flavor = f ∧ ArrayFlat.HasMethod initial true (ascii "function") ∧ ∃ z, Done z p

variable {f : Flavor} {p : Program}

theorem sound (ok : verify f p = true) : Passed f p := by
  obtain ⟨kind,result⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true kind,method,?_⟩
  cases eq : run p with
  | none => rw [eq] at result;cases result
  | some z =>
    refine ⟨z,?_⟩
    cases p with
    | primitive => exact resets_ok eq
    | getters => exact getters_ok eq
    | custom => exact custom_ok eq

def Pass (f : Flavor) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed f p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify f p = true) (mode : Bool) : Pass f mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayFlatSpecies

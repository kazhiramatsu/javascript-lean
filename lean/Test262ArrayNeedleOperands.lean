import Test262ArrayNeedleRealm

/-!
The explicit b.toString() term uses an actual array join. Bare object
arguments instead keep their identity. A fresh Object() cannot match
any object already allocated in the current heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

def resolve (locals : Locals) (h : Memory) : Operand → Option (V × Memory)
  | .atom d => some (.primitive d,h)
  | .ratio r => do return (.primitive (.number (← r.eval)),h)
  | .fresh =>
    let (i,t) := h.allocate plain
    some (.object i,t)
  | .one => do
    let .mixed _ one _ := locals | none
    return (.primitive one,h)
  | .float => do
    let .mixed _ _ n := locals | none
    return (.primitive (.number n),h)
  | .obj => do
    let .mixed .. := locals | none
    return (.object control,h)
  | .inner => do
    let .nested := locals | none
    return (.object control,h)
  | .joined => do
    let .nested := locals | none
    let (.normal (.primitive (.text s)),t) ← ArrayHolder.stringify 1 h control | none
    return (.primitive (.text s),t)

def actuals (locals : Locals) : Memory → List Operand → Option (List V × Memory)
  | h,[] => some ([],h)
  | h,a::rest => do
    let (v,t) ← resolve locals h a
    let (xs,z) ← actuals locals t rest
    return (v::xs,z)

inductive Evaluated (locals : Locals) : Memory → List Operand → List V → Memory → Prop
  | nil : Evaluated locals h [] [] h
  | step : resolve locals h a = some (v,t) → Evaluated locals t args vs z →
      Evaluated locals h (a::args) (v::vs) z

variable {h t : Memory} {v : V} {i : ObjectId} {o : Object}
  {locals : Locals} {args : List Operand} {vs : List V}

theorem actuals_iff : actuals locals h args = some (vs,t) ↔ Evaluated locals h args vs t := by
  constructor
  · intro ok
    induction args generalizing h vs with
    | nil => cases ok;exact .nil
    | cons a args ih =>
      rw [actuals] at ok
      obtain ⟨⟨_,_⟩,first,rest⟩ := unpack ok
      obtain ⟨⟨_,_⟩,later,done⟩ := unpack rest
      cases done
      exact .step first (ih later)
  · intro yes
    induction yes with
    | nil => rfl
    | step read _ ih =>
      rw [actuals,read]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem new_object (read : resolve locals h .fresh = some (v,t)) :
    ∃ i, v = .object i ∧ Boxing.Executes wrappers h .construct .undef ⟨.normal i,t,[]⟩ ∧
      Boxing.New h plain i t := by
  cases read
  exact ⟨_,rfl,Boxing.run_iff.mp rfl,(Boxing.allocated_new h root).1⟩

theorem fresh_distinct (read : resolve locals h .fresh = some (v,t))
    (existing : h.node i = some o) (m : Method) : ArraySearch.equal m (.object i) v = false := by
  obtain ⟨j,rfl,_,allocated⟩ := new_object read
  cases test : ArraySearch.equal m (.object i) (.object j) with
  | false => rfl
  | true =>
    have eq := (ArraySearch.object_identity m i j).mp test
    rw [eq,allocated.fresh] at existing
    cases existing

theorem explicit_conversion (read : resolve locals h .joined = some (v,t)) :
    ∃ s, locals = .nested ∧ v = .primitive (.text s) ∧
      ArrayJoin.Stringifies (ArrayHolder.dispatch 1) h (.object control)
        (.normal (.primitive (.text s)),t) ∧
      ∃ work, ArrayJoin.Executes ArrayHolder.joinOps h (.object control)
        .undef (.normal s,t) work ∧ work ≤ 1 := by
  cases locals with
  | simple | mixed => cases read
  | nested =>
    obtain ⟨⟨status,u⟩,called,done⟩ := unpack read
    cases status with
    | normal val =>
      cases val with
      | primitive d =>
        cases d with
        | text => cases done;exact ⟨_,rfl,rfl,(ArrayHolder.joined called).2.2⟩
        | _ => cases done
      | _ => cases done
    | _ => cases done
end JsProof.Test262.ArrayNeedle

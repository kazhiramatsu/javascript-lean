import Test262ArrayThisRealm
import Test262CallbackBranchTrace

/-!
Bind this with the real callback mode for each invocation. The
callback reads the receiver it got and then returns or saves its
answer in the selected lexical or global storage.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

abbrev Reply := Outcome State V

def getThis (h : Memory) (self : V) (k : Key) : Option V := do
  let .object i := self | none
  Indexed.read h i k

def runBody (p : Program) (h : Memory) (self : V) : Option Reply := do
  match p.form with
  | .strict _ _ _ v =>
    let ok := flag (GeneratorMeta.strict self .undef)
    return (.normal (flag v),← IteratorMutate.setValue h global correctKey ok)
  | .compareGlobal _ =>
    let x ← Indexed.read h global (key "global")
    return (.normal (flag (GeneratorMeta.strict self x)),h)
  | .explicit .. =>
    let answer ← getThis h self resKey
    return (.normal .undef,← IteratorMutate.setValue h global resultKey answer)
  | .shadow _ name .. =>
    let answer ← getThis h self (key name)
    if p.method = .forEach then
      return (.normal .undef,← IteratorMutate.setValue h control resultKey answer)
    return (.normal answer,h)
  | .empty => return (.normal .undef,h)

def Program.mode (p : Program) (strict : Bool) := strict || p.form.directive

def invoke (p : Program) (strict : Bool) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let (self,t) ← ArrayCallback.bindThis IteratorCells.box global (p.mode strict) h fn.thisArg
  runBody p t self

def ops (p : Program) (strict : Bool) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with
    invoke:=invoke p strict,allocate:=ArraySpecies.create IteratorMutate.species }

def Bound (p : Program) (strict : Bool) (h : Memory) (fn : Invocation) (out : Reply) :=
  fn.callback = .object mapFn ∧ ∃ self t,
    ArrayCallback.BindsThis IteratorCells.box global h (p.mode strict) fn.thisArg self t ∧
    runBody p t self = some out

variable {h t : Memory} {p : Program} {strict : Bool} {fn : Invocation} {out : Reply}

theorem bound_iff : invoke p strict h fn = some out ↔ Bound p strict h fn out := by
  constructor
  · intro ok
    obtain ⟨_,guarded',rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,hit,done⟩ := unpack rest
    exact ⟨of_decide_eq_true (guarded guarded'),_,_,ArrayCallback.bindThis_iff.mp hit,done⟩
  · rintro ⟨target,self,t,bind,done⟩
    rw [invoke,target]
    change (ArrayCallback.bindThis IteratorCells.box global (p.mode strict) h fn.thisArg).bind
      (fun pair => runBody p pair.2 pair.1) = some out
    rw [ArrayCallback.bindThis_iff.mpr bind]
    exact done

theorem event_body {log : Trail State} {ev}
    (ok : ArrayCallback.Executes (ops p strict) h p.request log)
    (mem : ev ∈ log.events) (called : ev.call = some fn) :
    ∃ prior result, Bound p strict prior fn result := by
  cases ok with
  | typeError | thrown => cases mem
  | ready prep visits =>
    obtain ⟨prior,result,ran⟩ := visits.called mem called
    rw [(BranchScripts.same_request prep).1] at ran
    exact ⟨_,_,bound_iff.mp ran⟩

theorem species {n i out} (ok : (ops p strict).allocate h i n = some out) :
    ArraySpecies.Creates IteratorMutate.species h i n out :=
  ArraySpecies.create_iff.mp ok

theorem explicit_binding {site x y b} (form : p.form = .explicit site x y b)
    (arg : fn.thisArg = .object expected) (ok : Bound p strict h fn out) :
    ∃ answer, Get IteratorCells.invoke h expected resKey (.object expected) h.nodes.length
      (.normal answer,h) ∧ out.1 = .normal .undef ∧
      Set IteratorCells.invoke h global resultKey answer (.object global) h.nodes.length
        (.normal true,out.2) := by
  obtain ⟨_,self,t,bind,done⟩ := ok
  have real := ArrayCallback.bindThis_iff.mpr bind
  rw [arg,ArrayCallback.object_this] at real
  cases real
  rw [runBody,form] at done
  obtain ⟨v,read,rest⟩ := unpack done
  obtain ⟨u,write,eq⟩ := unpack rest
  cases eq
  exact ⟨v,Indexed.get_data read _,rfl,IteratorMutate.assigned write⟩
end JsProof.Test262.ArrayThis

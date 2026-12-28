import Test262ArrayLiveCall

/-!
Each completed observation arises from an actual callback trace and
retains the original receiver. A saved result is assigned after traversal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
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

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)


def Goal.check (h : Memory) (v : V) : Goal → Bool
  | .normal => true
  | .flag name => checkedField h global (key name) (GeneratorMeta.flag true)
  | .result d => Properties.same v (.primitive d)
  | .counts n calls =>
    match v with
    | .object i => checkedField h i lengthKey (num n) &&
        checkedField h global ArrayOrder.calledKey (num calls)
    | _ => false

def saveResult (a : Action) (h : Memory) (v : V) : Option Memory :=
  match a with
  | .mark c => if c.answer.isSome then setValue h global valKey v else some h
  | _ => some h

def finish (p : Program) (tr : Trail State) : Option Memory := do
  let .normal v := tr.result | none
  guard (!tr.heap.extra.bad)
  let h ← saveResult p.action tr.heap v
  guard (p.goal.check h v)
  return h

def Program.run (p : Program) : Option (Trail State × Memory) := do
  let h ← p.setup
  guard (available p.method h source)
  let tr ← ArrayCallback.run (ops p) h (request p) p.items.length
  return (tr,← finish p tr)

def Complete (p : Program) (r : Trail State × Memory) :=
  ∃ h, p.setup = some h ∧ available p.method h source = true ∧
    ArrayCallback.Executes (ops p) h (request p) r.1 ∧
    r.1.events.length ≤ p.items.length ∧ finish p r.1 = some r.2 ∧
    ∀ ev ∈ r.1.events, ∀ fn, ev.call = some fn → ArrayCallback.LastArgument fn source ∧
      ∃ prior result, invoke p.action prior fn = some result

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {r : Trail State × Memory} {helper : Bool}

theorem counts_read {h i n calls} (ok : Goal.check h (.object i) (.counts n calls) = true) :
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num n),h) ∧
    Get IteratorCells.invoke h global ArrayOrder.calledKey (.object global)
      h.nodes.length (.normal (num calls),h) := by
  rw [Goal.check,Bool.and_eq_true] at ok
  exact ⟨checked_get ok.1,checked_get ok.2⟩

theorem saved {c h v t} (ok : saveResult (.mark c) h v = some t)
    (writes : c.answer.isSome = true) :
    Set IteratorCells.invoke h global valKey v (.object global) h.nodes.length
      (.normal true,t) := by
  rw [saveResult,writes,ite_eq_left rfl] at ok
  exact assigned ok

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨_,start,rest⟩ := unpack ok
    obtain ⟨_,got,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨_,start,guarded got,exec,bound,seen,fun _ mem _ called => body_called exec mem called⟩
  · rcases r with ⟨t,after⟩
    rintro ⟨h,start,found,exec,bound,ok,_⟩
    dsimp only at ok
    rw [Program.run,start]
    dsimp only [Bind.bind,Option.bind]
    rw [found,ArrayCallback.run_iff.mpr ⟨exec,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [ok]
    rfl

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨ok,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some t => exact ⟨ok,t,run_iff.mp hit⟩
  · rintro ⟨ok,t,done⟩
    rw [run_iff.mpr done]
    exact ⟨ok,rfl⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayLive

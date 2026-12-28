import Test262ArraySparseCall

/-!
Normal completion and every observable assertion, with an explicit
unabridged callback run and the arity of every call in its trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
def Body.check (h : Memory) (v : V) : Body → Bool
  | .arity _ _ _ d | .fold _ _ _ _ d => Properties.same v (.primitive d)
  | .identity m => checkedField h global calledKey (flag m.seeCall) &&
      checkedField h global matchedKey (flag m.seeMatch)

def Program.run (p : Program) : Option Memory := do
  let h ← p.setup
  guard (available p.method h source)
  let (.normal v,t) ← runMethod p h | none
  guard (!t.extra.bad && p.body.check t v)
  return t

def Complete (p : Program) (t : Memory) :=
  ∃ h v, p.setup = some h ∧ Prepared p.input (empty p.method p.body.variables) h ∧
    available p.method h source = true ∧
    Replayed (ops p) h (request p) (.normal v,t) ∧
    t.extra.bad = false ∧ p.body.check t v = true

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {t : Memory} {helper : Bool}

theorem complete (ok : p.run = some t) : Complete p t := by
  obtain ⟨h,start,rest⟩ := unpack ok
  obtain ⟨_,got,rest⟩ := unpack rest
  obtain ⟨⟨r,u⟩,ran,rest⟩ := unpack rest
  cases r with
  | normal v =>
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    have yes := guarded seen
    rw [Bool.and_eq_true,Bool.not_eq_true'] at yes
    exact ⟨h,v,start,prepared start,guarded got,replay ran,yes⟩
  | _ => cases rest

theorem unabridged (ok : Complete p t) :
    ∃ h v bound, p.setup = some h ∧ p.body.check t v = true ∧
      ∀ fuel, bound ≤ fuel → ArrayCallback.invoke (ops p) h (request p) fuel =
        some (.normal v,t) := by
  obtain ⟨h,v,start,_,_,proof,_,seen⟩ := ok
  obtain ⟨n,all⟩ := ArrayCallback.Gap.unabridged proof
  exact ⟨h,v,n,start,seen,all⟩

theorem observed_visits (ok : Complete p t) :
    ∃ h v tr, p.setup = some h ∧ ArrayCallback.Executes (ops p) h (request p) tr ∧
      (tr.result,tr.heap) = (.normal v,t) ∧ p.body.check t v = true ∧
      ∀ ev ∈ tr.events, ∀ fn, ev.call = some fn →
        arity fn.args = some (num (if p.method.folds then 4 else 3)) ∧
        ∃ prior result, invoke p.body prior fn = some result := by
  obtain ⟨h,v,start,_,_,⟨tr,exec,eq⟩,_,seen⟩ := ok
  exact ⟨h,v,tr,start,exec,eq,seen,fun _ mem _ called =>
    ⟨event_arity exec mem called,event_body exec mem called⟩⟩

theorem sound (ok : verify helper p = true) : Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some t => exact ⟨ok.1,t,complete ran⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArraySparse

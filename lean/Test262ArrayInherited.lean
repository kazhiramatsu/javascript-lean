import Test262ArrayInheritedCall

/-!
A full-source decision. The sparse list of requested positions
is only a proposal. Every accepted script recovers a standard
execution and the asserted observations on its final heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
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
def Claim.check (h : Memory) (v : V) : Claim → Bool
  | .truth => GeneratorMeta.truth v
  | .saved => checkedField h global resultKey (flag true)
  | .direct b => Properties.same v (flag b)
  | .valueAt i b =>
    match v with
    | .object j => checkedField h j (indexKey i) (flag b)
    | _ => false
  | .filtered n i =>
    match v with
    | .object j => checkedField h j lengthKey (num n) &&
      (Indexed.read h global sharedKey).any fun x => checkedField h j (indexKey i) x
    | _ => false

def Program.run (p : Program) : Option Memory := do
  let (i,h) ← p.setup
  guard (lookup p.method p.shape.direct i h)
  let (.normal v,t) ← runMethod p i h | none
  guard (!t.extra.bad && p.claim.check t v)
  return t

def Complete (p : Program) (t : Memory) :=
  ∃ i h v, p.setup = some (i,h) ∧ lookup p.method p.shape.direct i h = true ∧
    Replayed (ops p i) h (request p i) (.normal v,t) ∧
    t.extra.bad = false ∧ p.claim.check t v = true

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome

def Passed (helper : Bool) (p : Program) :=
  helper = false ∧ ∃ t, Complete p t

variable {p : Program} {t : Memory} {helper : Bool}

theorem complete (ok : p.run = some t) : Complete p t := by
  obtain ⟨⟨i,h⟩,start,rest⟩ := unpack ok
  obtain ⟨_,got,rest⟩ := unpack rest
  obtain ⟨⟨r,u⟩,ran,rest⟩ := unpack rest
  cases r with
  | normal v =>
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    have yes := guarded seen
    rw [Bool.and_eq_true,Bool.not_eq_true'] at yes
    exact ⟨i,h,v,start,guarded got,replay ran,yes⟩
  | _ => cases rest

theorem unabridged (ok : Complete p t) :
    ∃ i h v bound, p.setup = some (i,h) ∧ p.claim.check t v = true ∧
      ∀ fuel, bound ≤ fuel → ArrayCallback.invoke (ops p i) h (request p i) fuel =
        some (.normal v,t) := by
  obtain ⟨i,h,v,prepared,_,proof,_,seen⟩ := ok
  obtain ⟨n,all⟩ := ArrayCallback.Gap.unabridged proof
  exact ⟨i,h,v,n,prepared,seen,all⟩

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
end JsProof.Test262.ArrayInherited

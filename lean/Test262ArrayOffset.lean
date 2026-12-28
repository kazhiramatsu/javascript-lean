import Test262ArrayOffsetZero

/-!
Check all calls, then the global reads in source order. Each trial
starts in the heap left by its predecessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

def finish (w : Size) (h : Memory) :=
  match w with
  | .ordinary _ => true
  | .marked _ => checkedField h global stringKey (flag true) &&
      checkedField h global numericKey (flag true)

def run (w : Size) (r : Receiver) (i : ObjectId) : Memory → List Trial → Option Memory
  | h,[] => do guard (finish w h);return h
  | h,q::qs => do run w r i (← execute w r q i h) qs

inductive Sequence (w : Size) (r : Receiver) (i : ObjectId) : Memory → List Trial → Memory → Prop
  | done : finish w h = true → Sequence w r i h [] h
  | step : Executed w r q i h t → Sequence w r i t qs u → Sequence w r i h (q::qs) u

def Program.run (p : Program) : Option Memory := do
  let (i,h) ← setup p.size p.receiver
  ArrayOffset.run p.size p.receiver i h p.trials

def Complete (p : Program) (t : Memory) :=
  ∃ i h, setup p.size p.receiver = some (i,h) ∧ Sequence p.size p.receiver i h p.trials t

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {h t : Memory} {helper : Bool} {w : Size} {r : Receiver}
  {i : ObjectId} {qs : List Trial}

theorem sequence_iff : run w r i h qs = some t ↔ Sequence w r i h qs t := by
  constructor
  · intro ok
    induction qs generalizing h with
    | nil =>
      obtain ⟨_,observed,done⟩ := unpack ok
      cases done;exact .done (guarded observed)
    | cons q rest ih =>
      rw [run] at ok
      obtain ⟨_,ran,next⟩ := unpack ok
      exact .step (execute_iff.mp ran) (ih next)
  · intro yes
    induction yes with
    | done seen => rw [run,seen];rfl
    | step ran _ ih =>
      rw [run,execute_iff.mpr ran]
      exact ih

theorem run_iff : p.run = some t ↔ Complete p t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,all⟩ := unpack ok
    exact ⟨_,_,start,sequence_iff.mp all⟩
  · rintro ⟨_,_,start,all⟩
    rw [Program.run,start]
    exact sequence_iff.mpr all

theorem flags_read {m : Marks} (s : Sequence (.marked m) r i h qs t) :
    Get IteratorCells.invoke t global stringKey (.object global) t.nodes.length
      (.normal (flag true),t) ∧
    Get IteratorCells.invoke t global numericKey (.object global) t.nodes.length
      (.normal (flag true),t) := by
  induction s with
  | done seen =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp seen
    exact ⟨checked_get a,checked_get b⟩
  | step _ _ ih => exact ih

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
end JsProof.Test262.ArrayOffset

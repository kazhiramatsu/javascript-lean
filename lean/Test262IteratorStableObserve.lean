import Test262IteratorStableCall

/-!
The inner map loop checks each output after callback execution, using
the kind of the element saved before incrementing. Filter checks the
produced array length and indexed properties. Reducing from the right
reverses the collector once before the final conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)


def converted (useNumber : Bool) (v : V) : Option Datum :=
  if useNumber then (observed v).map Datum.number
  else match v with | .primitive d => some d | _ => none

def collected (m : Method) (h : Memory) : List Datum :=
  if m = .reduceRight then h.extra.logRev else h.extra.logRev.reverse

def numbers : List Datum → Option (List Datum)
  | [] => some []
  | x::xs => do
    let v ← converted true (.primitive x)
    return v::(← numbers xs)

def compareSlots (h : Memory) (id : Nat) (conv : Bool) (i : Nat) : List Datum → Bool
  | [] => true
  | d::ds =>
    decide ((Indexed.read h id (indexKey i)).bind (converted conv) = some d) &&
    compareSlots h id conv (i+1) ds

def mappedSlots (h : Memory) (id i : Nat) : List Datum → Bool
  | [] => true
  | d::ds =>
    match increment d with
    | none => false
    | some x =>
      decide (Indexed.read h id (indexKey i) = some (.primitive x)) &&
      mappedSlots h id (i+1) ds

inductive Compared (h : Memory) (id : Nat) (conv : Bool) : Nat → List Datum → Prop where
  | done : Compared h id conv i []
  | slot : Indexed.read h id (indexKey i) = some v → converted conv v = some d →
      Compared h id conv (i+1) ds → Compared h id conv i (d::ds)

inductive Mapped (h : Memory) (id : Nat) : Nat → List Datum → Prop where
  | done : Mapped h id i []
  | slot : increment d = some x → Indexed.read h id (indexKey i) = some (.primitive x) →
      Mapped h id (i+1) ds → Mapped h id i (d::ds)

variable {h : Memory} {id i : Nat} {conv : Bool} {ds : List Datum}

theorem compared (ok : compareSlots h id conv i ds = true) : Compared h id conv i ds := by
  induction ds generalizing i with
  | nil => exact .done
  | cons d ds ih =>
    rw [compareSlots,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨v,read,result⟩ := unpack ok.1
    exact .slot read result (ih ok.2)

theorem mapped_all (ok : mappedSlots h id i ds = true) : Mapped h id i ds := by
  induction ds generalizing i with
  | nil => exact .done
  | cons d ds ih =>
    rw [mappedSlots] at ok
    cases value : increment d with
    | none => rw [value] at ok;cases ok
    | some x =>
      rw [value] at ok
      obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .slot value (of_decide_eq_true hit) (ih rest)

def resultId := initial.nodes.length

def inner (m : Method) (h : Memory) (v : V) : Bool :=
  if m = .map then
    decide (v = .object resultId) && mappedSlots h resultId 0 h.extra.logRev.reverse
  else true

def Expected.accept (m : Method) (h : Memory) (v : V) : Expected → Bool
  | .scalar conv d => decide (converted conv v = some d)
  | .filtered conv ds => decide (v = .object resultId ∧
      Indexed.read h resultId lengthKey = some (ArrayFrom.index ds.length)) &&
      compareSlots h resultId conv 0 ds
  | .captured ds => inner m h v && decide (numbers (collected m h) = some ds)

def Expected.Verified (m : Method) (h : Memory) (v : V) : Expected → Prop
  | .scalar conv d => converted conv v = some d
  | .filtered conv ds => v = .object resultId ∧
      Indexed.read h resultId lengthKey = some (ArrayFrom.index ds.length) ∧
      Compared h resultId conv 0 ds
  | .captured ds => (m = .map → v = .object resultId ∧
      Mapped h resultId 0 h.extra.logRev.reverse) ∧ numbers (collected m h) = some ds

theorem Expected.verified {m : Method} {v : V} {x : Expected} (ok : x.accept m h v = true) :
    x.Verified m h v := by
  cases x with
  | scalar => rw [accept,decide_eq_true_eq] at ok;exact ok
  | filtered =>
    rw [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,compared ok.2⟩
  | captured =>
    rw [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨?_,ok.2⟩
    intro same
    have check := ok.1
    rw [inner,ite_eq_left same,Bool.and_eq_true,decide_eq_true_eq] at check
    exact ⟨check.1,mapped_all check.2⟩
end JsProof.Test262.IteratorStable

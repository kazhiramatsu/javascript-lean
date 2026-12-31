import Test262SmTypedFindVisits

/-!
Check typed receiver validation before callback validation. The eight invalid receivers are traversed with a callable argument. The two invalid callbacks instead enter with a valid view and retain its captured length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedVisits
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

open ArrayCallback (Invocation Progress Trail)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayStates (callbackId)
open SmTypedData (Admitted Constructed physical construct floats selected)

open TypedCallbackGate (Candidate enter)
open TypedCallback (entry)
open SmTypedWalk (store first)
open ArrayCallback.Dense (request buffer ops events)

theorem standard (m : ArrayCallback.Method) : Method (entry m) :=
  ⟨TypedCallback.found _,rfl,by cases m <;> rfl⟩

structure Gate (c : Ctor) (m : ArrayCallback.Method) (n : Nat) : Prop where
  header : Header (entry m) c
  valid :
    let h := (config c.element n).store (live c.element n)
    TypedArrays.validate h.slots h.load target = .normal (SmTypedSeries.view c.element n)
  method : ∀ args, TypedArrayBrands.call ((config c.element n).store (live c.element n))
    (.object (entry m).id) target args = none
  length : (SmTypedSeries.view c.element n).length = some n
  ok : enter (config c.element n) (live c.element n) .function = .continueAt n
  invalid : ∀ arg : Candidate, arg.bad = true ↔
    enter (config c.element n) (live c.element n) arg = .callbackError n

theorem gate (c : Ctor) (m : ArrayCallback.Method) (small : n ≤ 4096) : Gate c m n := by
  have data := SmTypedSet.built c.element small
  have checked : TypedArrays.validate ((config c.element n).store (live c.element n)).slots
      ((config c.element n).store (live c.element n)).load target =
      .normal ((config c.element n).record (live c.element n)) := data.made.validated
  refine ⟨(standard m).header _,checked,fun args =>
    ((standard m).receiver c.element small args).1,data.available,?_,fun arg =>
    (TypedCallbackGate.rejects _ _ checked data.available arg).symm⟩
  change (match TypedArrays.validate _ _ target with
    | .normal w =>
      if ((config c.element n).store (live c.element n)).callable (.object callbackId)
      then TypedCallbackGate.Decision.continueAt (w.length.getD 0)
      else .callbackError (w.length.getD 0)
    | _ => .receiverError) = _
  rw [checked]
  change TypedCallbackGate.Decision.continueAt
    (((config c.element n).record (live c.element n)).length.getD 0) = _
  rw [data.available];rfl

def values : List V :=
  [.undef,.primitive .null,flag true,num 1,.primitive (.text (ascii "foo")),
   .object first,.object (first+1),.symbol 0]

def eachBad (e : Element) (m : ArrayCallback.Method) (x : V) := decide
  (TypedArrayBrands.call (store e) (.object (entry m).id) x [.object callbackId] =
    some (.fail .slot))

def group : Store := ⟨[{},buffer (some 0) values,fn 0 "" 1],()⟩

structure Wrong (c : Ctor) (m : ArrayCallback.Method) (n : Nat) : Prop where
  callback : (store c.element).callable (.object callbackId) = true
  receivers : ∀ v ∈ values, TypedArrayBrands.call (store c.element) (.object (entry m).id) v
    [.object callbackId] = some (.fail .slot)
  visits : ArrayCallback.Executes (ops deny 2 (eachBad c.element m)) group (request 1 2)
    ⟨.normal .undef,group,events 1 2 0 values⟩
  omitted : enter (config c.element n) (live c.element n) .missing = .callbackError n
  number : enter (config c.element n) (live c.element n) (.scalar (.number (.ofNat 1))) =
    .callbackError n

theorem wrong (ok : Gate c m n) : Wrong c m n := by
  have missing : ∀ v ∈ values, TypedArrays.read (store c.element).slots v = none :=
    fun v hit => of_decide_eq_true ((Values.checked_all (fun z =>
      decide (TypedArrays.read (store c.element).slots z = none)) values).mp rfl v hit)
  have rejected := fun v hit => (standard m).reject (missing v hit) [.object callbackId]
  have all : values.all (eachBad c.element m) = true :=
    (Values.checked_all ..).mpr (fun v hit => decide_eq_true (rejected v hit))
  exact ⟨rfl,rejected,ArrayCallback.Dense.executes deny 2
    (show group.node 1 = some (buffer (some 0) values) by rfl) (by decide) all,
    (ok.invalid _).mp rfl,(ok.invalid _).mp rfl⟩

end JsProof.Test262.SmTypedVisits

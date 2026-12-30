import Test262RegExpInstanceStorageLayout
import ObjectArrayCreate

/-! The factory array is private and does not escape. Its projection
checks ordinary indexed, length and method reads on distinct receivers.
The final random comparison is universally quantified. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

def choices : Object := (Arrays.literal (some 1)
  [some (.object 2),some (.object 3)]).getD {}

def choiceHeap (p : Plan) : World :=
  ⟨[{},proto 0,
    proto 0 [(key "msg",.fresh (.primitive (.text p.ordinaryLabel))),
      (key "get",.fresh (.object 4))],
    proto 0 [(key "msg",.fresh (.primitive (.text p.compiledLabel))),
      (key "get",.fresh (.object 5))],
    proto 0,proto 0,choices],{}⟩

def Selection (h : World) (index row fn : Nat) (msg : Text) :=
  Get getter h 6 (Assign.indexKey index) (.object 6) 3 (.normal (.object row),h) ∧
  Get getter h row (key "msg") (.object row) 3 (.normal (.primitive (.text msg)),h) ∧
  Get getter h row (key "get") (.object row) 3 (.normal (.object fn),h)

def Chosen (p : Plan) :=
  Arrays.literal (some 1) [some (.object 2),some (.object 3)] = some choices ∧
  Get getter (choiceHeap p) 6 Assign.lengthKey (.object 6) 3 (.normal (natValue 2),choiceHeap p) ∧
  Selection (choiceHeap p) 0 2 4 p.ordinaryLabel ∧
  Selection (choiceHeap p) 1 3 5 p.compiledLabel

theorem chosen (p : Plan) : Chosen p :=
  ⟨rfl,get_iff.mpr rfl,⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩⟩

def evaluate (p : Plan) := if permitted p then run first p.commands else none

def execute (items : Program) := (produced items).bind evaluate
def check (items : Program) := (execute items).isSome

def Verified (items : Program) : Prop :=
  ∃ p t, produced items = some p ∧
    dynamicSites p.commands = [Assignments.ascii payload,Assignments.ascii payload] ∧
    Chosen p ∧ Runs first p.commands t ∧
    ∀ r : Number, r.lt (Number.ofNat 1) = true → r.gt (Number.ofNat p.threshold) = false

theorem verified (ok : check items = true) : Verified items := by
  have ex : ∃ t, execute items = some t := by
    unfold check at ok
    cases done : execute items with
    | none => rw [done] at ok; cases ok
    | some t => exact ⟨t,rfl⟩
  obtain ⟨_,done⟩ := ex
  obtain ⟨p,yes,done⟩ := Assign.bind_some_iff.mp done
  unfold evaluate at done
  split at done
  next good =>
    obtain ⟨fixed,bound,safe⟩ := of_decide_eq_true good
    exact ⟨p,_,yes,fixed,chosen p,ran done,fun r hyp => no_repeat r hyp bound safe⟩
  next => cases done

end JsProof.Test262.RegExpInstanceStorage

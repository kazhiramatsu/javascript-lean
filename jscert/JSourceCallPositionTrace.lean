import JSourceCallPositionUpdate

/-!
Retain which command issued a loop request and whether this was its
first test or a second test after the update. Erasure recovers the entire
CallVisit probe list, in order and with all repeated requests.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallVisit (Probe Rule Event events candidates scan localState)
variable {s : Flow.World} {x : Flow.Val} {cmds : List Param.Command} {n : Nat}
  {e : Event} {accepts : Rule}

inductive Focus where
  | invoke
  | test (command : Nat) (afterUpdate : Bool)
  deriving Repr, DecidableEq

structure Detail where
  probe : Probe
  focus : Focus

def notes (e : Event) (s : Flow.World) : Nat → Flow.Val → List Param.Command → List Detail
  | _, _, [] => []
  | i, _, .write b :: cs => notes e s (i+1) (Flow.flag b) cs
  | i, x, .reset jump :: cs =>
    let op := Param.request jump false
    let tail := notes e s (i+1) (Param.after x) cs
    ⟨⟨e,op,Param.state s x⟩,.test i false⟩ ::
      if Flow.truth x then ⟨⟨e,op,Param.state s (Flow.flag false)⟩,.test i true⟩ :: tail else tail

def detail (s : Flow.World) (e : Event) : List Detail :=
  ⟨⟨e,e.request,s⟩,.invoke⟩ :: notes e (localState s .undef) 0
    (GuardInput.actual e.record.inputs) e.record.source.cmds

def traces (q : Code) (n : Nat) (x : Flow.Val) (s : Flow.World) : List Detail :=
  (events n 0 x q).flatMap (detail s)

def first (accepts : Rule) (n : Nat) (q : Code) (x : Flow.Val) (s : Flow.World) : Option Detail :=
  (traces q n x s).find? fun d => !accepts d.probe.request d.probe.state

theorem notes_map (e : Event) (s : Flow.World) (i : Nat) (x : Flow.Val) (cmds : List Param.Command) :
    (notes e s i x cmds).map Detail.probe =
      (CallVisit.loops s x cmds).map fun pt => ⟨e,pt.1,pt.2⟩ := by
  induction cmds generalizing i x with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | write => exact ih _ _
    | reset jump =>
      cases truth : Flow.truth x <;>
        simp only [notes,CallVisit.loops,CallVisit.probes,truth,Bool.false_eq_true,
          ↓reduceIte,List.cons_append,List.nil_append,List.map_cons,ih]

theorem detail_map (e : Event) (s : Flow.World) :
    (detail s e).map Detail.probe = (e.points s).map fun pt => ⟨e,pt.1,pt.2⟩ := by
  rw [detail,List.map_cons,notes_map,Event.points,List.map_cons]

theorem traces_map : (traces q n x s).map Detail.probe = candidates q n x s := by
  rw [traces,List.map_flatMap,candidates]
  simp only [detail_map]

theorem first_map : (first accepts n q x s).map Detail.probe = scan accepts n q x s := by
  rw [scan,← traces_map,List.find?_map]; rfl

theorem scan_iff {probe : Probe} :
    scan accepts n q x s = some probe ↔
      ∃ d, first accepts n q x s = some d ∧ d.probe = probe := by
  rw [← first_map,Option.map_eq_some_iff]

theorem first_iff {d : Detail} : first accepts n q x s = some d ↔
    accepts d.probe.request d.probe.state = false ∧
      ∃ earlier later, traces q n x s = earlier ++ d :: later ∧
        ∀ item ∈ earlier, accepts item.probe.request item.probe.state = true := by
  rw [first,List.find?_eq_some_iff_append]
  simp

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.notes_map
#print axioms JsProof.JSCert.Source.CallPosition.detail_map
#print axioms JsProof.JSCert.Source.CallPosition.traces_map
#print axioms JsProof.JSCert.Source.CallPosition.first_map
#print axioms JsProof.JSCert.Source.CallPosition.scan_iff
#print axioms JsProof.JSCert.Source.CallPosition.first_iff

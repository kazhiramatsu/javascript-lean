import FlowTypedOwnInfinityBuild
import FlowTypedSequenceObjectBatch

/-! The iterator frame bound can depend on the callback. Each
successful trace fixes all three observed counts against the actual
constructor log, and the last lookup sees the same counter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinityComposition
open TypedOwnInfinity
open Objects (Heap)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open TypedInputCells (State)
open GeneratorMeta (V key num)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
variable {p : TypedOwnInfinity.Program} {e : Element} {v : Nat}
open Objects.TypedArrays.Static (End)
open TypedInputCellsComposition (models port)
open TypedSequencePlans (Eventually Report objectCall object_iff finish)
open TypedInput (request)
open TypedInputCells (ops)
variable {out : End State} {n : Nat}

def issue (p : TypedOwnInfinity.Program) (e : Element) :=
  let big := decide (p.family = .big)
  objectCall (port big (call big)) (ops big (call big)) e request initial

def checkOutput (p : TypedOwnInfinity.Program) (e : Element) (r : Report State) :=
  let v := count r.2.extra
  (expect (p.written = v)).bind fun _ => (detach e).bind fun _ =>
    (afterRelease e v false zeros).bind fun _ => expect (p.final = v)

def callback (p : TypedOwnInfinity.Program) (n : Nat) (e : Element) : Code Unit Unit :=
  (expect (p.first = count initial.extra)).bind fun _ =>
    (issue p e n).bind (checkOutput p e)

theorem output_iff (r : Report State) :
    Trace (checkOutput p e r) () () () ↔
      p.written = count r.2.extra ∧ Trace (detach e) () () () ∧
      Trace (afterRelease e (count r.2.extra) false zeros) () () () ∧
      p.final = count r.2.extra := by
  dsimp only [checkOutput]
  rw [followed,expect_iff,followed,followed,expect_iff]

theorem callback_iff (known : Trace (issue p e n) () (finish out) ()) :
    Trace (callback p n e) () () () ↔
      p.first = count initial.extra ∧ p.written = count out.heap.extra ∧
      Trace (detach e) () () () ∧ Trace (afterRelease e (count out.heap.extra) false zeros) () () ()
        ∧ p.final = count out.heap.extra := by
  rw [callback,followed,expect_iff]
  apply and_congr_right
  intro _
  refine Iff.trans ?_ (output_iff (finish out))
  rw [Trace,Trace,Flow.Linear.trace_iff,Flow.Linear.trace_iff,Flow.Linear.sequence,
    Flow.Linear.trace_iff.mp known]
  rfl

def Side (p : TypedOwnInfinity.Program) (e : Element) :=
  ∃ out, Built (decide (p.family = .big)) e out ∧ Moved e (count out.heap.extra)

theorem observed_iff :
    (Eventually (fun n => Trace (callback p n e) () () ()) ∧ Side p e) ↔ Observed p e := by
  constructor
  · rintro ⟨⟨n,test⟩,out,built,moved⟩
    obtain ⟨m,known⟩ := (object_iff (models _ _)).mpr built.2.2.1
    obtain ⟨first,wrote,_,_,last⟩ := (callback_iff (p:=p)
      (known (max n m) (Nat.le_max_right _ _))).mp (test _ (Nat.le_max_left _ _))
    exact ⟨out,built_iff.mp built,first,wrote,moved_iff.mp moved,last⟩
  · rintro ⟨out,built,first,wrote,moved,last⟩
    have paused := moved_iff.mpr moved
    have made := built_iff.mpr built
    obtain ⟨n,known⟩ := (object_iff (models _ _)).mpr made.2.2.1
    have ⟨_,_,_,_,detached,_,_,_,_,probes⟩ := paused
    exact ⟨⟨n,fun m le => (callback_iff (p:=p) (known m le)).mpr
      ⟨first,wrote,detached,probes false zeros,last⟩⟩,
      out,made,paused⟩

end JsProof.Test262.TypedOwnInfinityComposition

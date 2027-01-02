import FlowTypedSetBigIntPost
import FlowTypedTransferResume

/-! Lift a call from its own source realm to the edit log shared by
successive commands. The frame bound is not a program observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigIntComposition
open TypedSetBigInt
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetPrimitive (State)
open TypedSetStore (Edits image Concrete Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
open TypedSequencePlans (Eventually)
open Flow.Linear (Code effect fetch require isolate)
open GeneratorMeta (V)
open Values (Number)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {n fuel : Nat} {old next last : Edits}
  {x y : Number} {cmd : Command} {ans : Answer} {z u : End State}
  {cs ds : List Command} {p : TypedSetBigInt.Program}
open TypedColumn (lane)
open TypedSetPrimitiveComposition (models port)

def literal (xs : List V) (old : Edits) : Code Unit Unit :=
  (assertResult (fetch (Objects.Arrays.literal (some 0) (xs.map some)) .done)
    (source xs)).bind fun _ =>
      expect ((start xs old).node 8 = none)

theorem literal_iff {xs : List V} :
    Trace (literal xs old) () () () ↔
      Objects.Arrays.literal (some 0) (xs.map some) = some (source xs) ∧
      (start xs old).node 8 = none := by
  rw [literal,followed,expect_iff,assert_iff,Trace,Flow.VM.execution_iff,
    Flow.Linear.fetch_done,and_iff_left rfl]

def call (e : Element) (n : Nat) (f : Factory) (x : Number) (fuel : Nat)
    (cmd : Command) (old : Edits) : Code Unit Edits :=
  (literal (cmd.items x) old).bind fun _ =>
    (TypedTransferPlans.run (port (lane e) .big) context (ops e n)
      (start (cmd.items x) old) .start fuel).bind (post e n f old cmd.answer)

def move (e : Element) (n : Nat) (f : Factory) (x : Number) (fuel : Nat)
    (cmd : Command) : Code Edits Unit :=
  .read fun old =>
    (isolate () (call e n f x fuel cmd old)).bind fun r => .write r.1 (.done ())

theorem move_iff :
    Trace (move e n f x fuel cmd) old () next ↔
      Trace (call e n f x fuel cmd old) () next () := by
  rw [move,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,Flow.Runs.read_iff,
    Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨es,⟨⟩⟩,_,start,finish⟩
    cases Flow.Runs.write_iff.mp finish
    exact (Flow.Linear.isolate_iff.mp start).1
  · exact fun h => ⟨(next,()),old,Flow.Linear.isolate_iff.mpr ⟨h,rfl⟩,.write .done⟩

theorem single (method : Methods e n f) (ok : Trace (move e n f x fuel cmd) old () next) :
    (∃ z, Completed e n old cmd next x z) ∧ Concrete (initialCells n) next e f := by
  rw [move_iff,call,followed,literal_iff,ops,
    TypedTransferPlans.then_iff (models (lane e) .big n)] at ok
  obtain ⟨⟨src,free⟩,z,run,tail⟩ := ok
  obtain ⟨post,bytes,write⟩ := (post_iff method).mp tail
  exact ⟨⟨z,src,free,Objects.TypedArrays.Transfer.sound run,post,write⟩,bytes⟩

theorem continue_call (method : Methods e n f)
    (ok : Completed e n old cmd next x z) (bytes : Concrete (initialCells n) next e f) :
    Eventually (fun fuel => Trace (move e n f x fuel cmd) old () next) := by
  obtain ⟨start,ready⟩ := ok.trace.complete
  refine ⟨start,fun fuel enough => ?_⟩
  dsimp only
  rw [move_iff,call,followed,literal_iff,ops,
    TypedTransferPlans.then_iff (models (lane e) .big n)]
  exact ⟨⟨ok.sourceOK,ok.fresh⟩,z,ready fuel enough,
    (post_iff method).mpr ⟨ok.post,bytes,ok.writes⟩⟩

theorem common (a : Completed e n old cmd next x z)
    (b : Completed e n old cmd last y u) : next = last := by
  cases cmd with
  | power => exact (a.unchanged (.inl rfl)).trans (b.unchanged (.inl rfl)).symm
  | set =>
    cases a.trace.unique b.trace
    exact a.writes.symm.trans b.writes

end JsProof.Test262.TypedSetBigIntComposition

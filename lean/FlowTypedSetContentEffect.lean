import FlowTypedSetTablesEntry
import FlowTypedStorageRead
import Test262TypedSetContent

/-! Observe the indexed read at the destination for all lookup hooks.
The mismatched-content path stops at the kind check with unchanged bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContentComposition
open TypedSetContent
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetCopy (slots load fresh merge)
open TypedStaticStore (record layout)
open TypedSetTablesComposition (Created created_iff Moved moved_iff)
open TypedSetGateComposition (Linked linked_iff)
open Flow.Linear (Code)
open Flow.TypedTransfer (Execution execution_iff rawPort raw_models)
open DataViewFlow (Trace)
open Values (Datum)
open Objects.DataViews (Bytes)
variable {a b : Witness} {h t : Bytes} {le half : Bool} {x : Datum} {k : Family} {m : Mode}
  {f g : Factory} {e d : Element} {p : TypedSetContent.Program} {flags : Features}

def Cell (b : Witness) (le : Bool) (last : Bytes) (x : Datum) :=
  ∀ (call : Objects.Calls Unit) (h : Objects.Heap Unit) (fuel : Nat),
    TypedStorage.Read call ⟨b,le,last⟩ h (Objects.Assign.indexKey 0) (.object b.id)
      fuel (.normal (.primitive x)) h

theorem cell_iff : Cell b le t x ↔ checkCell b le t x :=
  ⟨fun ok call h fuel => TypedStorage.read_iff.mp (ok call h fuel),
    fun ok call h fuel => TypedStorage.read_iff.mpr (ok call h fuel)⟩

def Outcome (x : Datum) (k : Family) (a b : Witness) (le : Bool) (h : Bytes) (m : Mode) :=
  if m = .between then
    ∃ t, Moved a b le .undef 0 [zero k] [x] h t ∧
      (∀ j, t a.view.buffer j = h a.view.buffer j) ∧ Cell b le t x
  else Execution (rawPort (slots a b) (load a b)) (remote a b .undef)
    (rawOps (slots a b) (load a b)) ⟨[],h⟩ .start ⟨.kind,.typeError,⟨[],h⟩⟩

theorem outcome_iff : Outcome x k a b le h m ↔ Observed x k a b le h m := by
  unfold Outcome
  constructor
  · by_cases mode : m = .between
    · rw [ite_eq_left mode]
      subst m
      rintro ⟨t,move,same,read⟩
      exact .returned (moved_iff.mp move) same (cell_iff.mp read)
    · rw [ite_eq_right mode]
      exact fun ok => .threw mode ((execution_iff (raw_models _ _)).mp ok)
  · intro ok
    cases ok with
    | returned move same read =>
      rw [ite_eq_left rfl]
      exact ⟨_,moved_iff.mpr move,same,cell_iff.mpr read⟩
    | threw mode run =>
      rw [ite_eq_right mode]
      exact (execution_iff (raw_models _ _)).mpr run

def Row (p : TypedSetContent.Program) (e d : Element) (f g : Factory) (le : Bool) (h : Bytes) :=
  (∀ cap, Linked (layout 1 d (p.mode.factory g)) cap) ∧
  ∃ dst, Created .factory [zero p.mode.target] d (p.mode.factory g) le dst ∧
    Outcome p.value p.mode.target (fresh 1 e f) (record 1 d (p.mode.factory g))
      le (merge h dst) p.mode

theorem row_iff : Row p e d f g le h ↔ Visit p e d f g le h := by
  constructor
  · rintro ⟨look,t,create,out⟩
    exact ⟨fun cap => linked_iff.mp (look cap),t,created_iff.mp create,outcome_iff.mp out⟩
  · intro ok
    obtain ⟨t,create,out⟩ := ok.actual
    exact ⟨fun cap => linked_iff.mpr (ok.ready cap),t,created_iff.mpr create,outcome_iff.mpr out⟩

end JsProof.Test262.TypedSetContentComposition

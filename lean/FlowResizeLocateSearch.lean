import FlowResizeLocateAccess

/-! The eight-cell capacity bounds the complete search window,
including descending searches. Recover the prefix and first actual
match from the one trace used to return the answer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open IteratorLocate (Searched request selection after Found)
open Objects.ArraySearch (answer)
variable {z : Objects.ArraySearch.Trail IteratorResizeCallback.State}

theorem bounded (small : s.size ≤ 8) (ok : Searched r s big m needle off val z) :
    z.keys.length ≤ 8 := by
  let w := after m (cells r s) off
  have bound : z.keys.length ≤ w.count - 0 := ok.traversal.bound
  have cap : w.length = cells r s := Objects.ArraySearch.window_length ..
  rw [Nat.sub_zero] at bound
  have len : z.keys.length ≤ w.length := Nat.le_trans bound (Nat.sub_le ..)
  rw [cap] at len
  exact Nat.le_trans len (Nat.le_trans (IteratorLocate.bound r s) small)

def search (r : Region) (s : Buffer) (big : Bool) (m : Method) (needle : Option Nat)
    (off : Option Number) (val : Datum) : Code Unit Unit :=
  let cmd := Flow.IndexSearch.run (methods r s big) (ops r s big) (request big m needle off) 8
  (isolate initial cmd).bind fun pair =>
    require (pair.1.result.map (answer m) = .normal (.primitive val)) (.done ())

theorem search_iff (small : s.size ≤ 8) :
    Trace (search r s big m needle off val) () () () ↔
      ∃ z, Searched r s big m needle off val z := by
  rw [Trace,Flow.VM.execution_iff,search]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨z,t⟩,⟨⟩,scan,done⟩
    have actual := Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp scan).1
    obtain ⟨calls,_,_⟩ := (Flow.IndexSearch.visits (methods_iff ..)).mp actual
    have walked : Objects.ArraySearch.Visits (selection r s big m needle off) initial 0 z := by
      cases calls with
      | typeError prep | thrown prep =>
        rw [IteratorLocate.prepared _ small] at prep;cases prep
      | ready prep visits =>
        rw [IteratorLocate.prepared _ small] at prep;cases prep;exact visits
    exact ⟨z,calls,walked,walked.schedule,(Flow.Linear.require_iff.mp done).1,
      fun _ hit => ⟨walked.first hit⟩,walked.miss⟩
  · rintro ⟨z,ok⟩
    have scan := (Flow.IndexSearch.visits (methods_iff ..)).mpr
      ⟨ok.execution,bounded small ok,rfl⟩
    exact ⟨(z,z.heap),(),Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp scan,rfl⟩,
      Flow.Linear.require_iff.mpr ⟨ok.result,.done⟩⟩

end JsProof.Test262.ResizeLocate

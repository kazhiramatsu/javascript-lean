import FlowClassArrayForwardResolve
import FlowClassSearchAccess

/-! A search on the arguments object uses ordinary inherited property
    reads. The common scanner chooses HasProperty or Get according to
    the selected method and visits only the realized key prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

def methods : Flow.IndexSearch.Methods State Empty Empty where
  box v := .action (fun h => FrameScripts.boxed h v) "unsupported box"
  get i k := (field i k).bind fun v => .done (.normal v)
  has := SearchScripts.SearchFlow.has
  convert v := .action (fun h =>
    FrameScripts.liftResult h (JoinScripts.numericPrimitive (FrameScripts.effects h) v))
      "unsupported offset conversion"

theorem models : Flow.IndexSearch.Models Flow.Linear.machine methods FrameScripts.base := by
  constructor
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,Flow.Linear.action]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,Flow.Linear.sequence,field_reads i k h]
    dsimp only [FrameScripts.base]
    cases FrameScripts.read h i k <;> rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,SearchScripts.SearchFlow.has_effect]
    rfl
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,Flow.Linear.action]
    rfl

def search (i : ObjectId) (m : ArraySearch.Method) (needle : V) : Code (Objects.Completion V) :=
  Flow.IndexSearch.invoke methods FrameScripts.base ⟨m,.object i,needle,none⟩ SearchScripts.budget

theorem search_effect (i m needle h) :
    effect (search i m needle) h =
      ArraySearch.invoke FrameScripts.base h ⟨m,.object i,needle,none⟩ SearchScripts.budget :=
  Flow.Linear.effect_of_implements
    (Flow.IndexSearch.invoke_iff models ⟨m,.object i,needle,none⟩ SearchScripts.budget) h

theorem searched {i m needle h c t} :
    Runs Flow.Linear.machine (search i m needle) h c t ↔
    ∃ tr, ArraySearch.Searches FrameScripts.base h ⟨m,.object i,needle,none⟩ tr ∧
      tr.keys.length ≤ SearchScripts.budget ∧
      (tr.result.map (ArraySearch.answer m),tr.heap) = (c,t) := by
  rw [Flow.Linear.runs_iff,search_effect,ArraySearch.invoke_iff]

end JsProof.Test262.ForwardScripts.ForwardFlow

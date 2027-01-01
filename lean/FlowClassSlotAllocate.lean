import FlowClassSlotLinks

/-! Build one ordinary own data slot per actual, including explicit
    undefined, followed by length and a fresh arguments identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def cells : Nat → List V → Code (List (Key × Descriptor))
  | _, [] => .done []
  | n, x::xs => (cells (n+1) xs).bind fun tail =>
    .done ((Assign.indexKey n,.fresh x)::tail)

theorem cells_effect (n xs h) :
    effect (cells n xs) h = some (Arrays.cells n (xs.map some),h) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [cells,sequence,ih]; rfl

def visible (vs : List V) : Code Object :=
  (cells 0 vs).bind fun entries =>
  let obj : Object := {
    prototype := some root
    properties := (Assign.lengthKey,Arrays.lengthDesc vs.length true)::entries }
  .done (obj.put Assign.lengthKey (Arguments.size vs.length))

theorem visible_effect (vs h) :
    effect (visible vs) h = some (Arguments.visible root vs,h) := by
  rw [visible,sequence,cells_effect]; rfl

def make (vs : List V) : Code ObjectId :=
  insist (decide (vs.length ≤ Arrays.maxLength)) <|
  (visible vs).bind fun o =>
  (emit fun h : Store => h.allocate o).bind fun i =>
  .read fun t => .write {t with extra := {t.extra with
    argumentObjects := i :: t.extra.argumentObjects}} (.done i)

theorem made {h t vs i} :
    Runs machine (make vs) h i t ↔
      actuals h vs = some (.normal (.object i),t) := by
  rw [make,Flow.Linear.insisting,decide_eq_true_eq,Flow.Linear.runs_iff,sequence,visible_effect,
    actuals]
  by_cases ok : vs.length ≤ Arrays.maxLength
  · rw [and_iff_right ok,show (guard (vs.length ≤ Arrays.maxLength) : Option Unit) = some () by
      unfold guard; rw [ite_eq_left ok]; rfl]
    constructor <;> intro eq <;> cases eq <;> rfl
  · rw [show (guard (vs.length ≤ Arrays.maxLength) : Option Unit) = none by
      unfold guard; rw [ite_eq_right ok]; rfl]
    exact ⟨fun h => False.elim (ok h.1), fun h => nomatch h⟩

end JsProof.Test262.ArgumentScripts.MapFlow

import JSourceCallReportMarks

/-!
A child's call range is its parent's operand range. Keep the first
label for each distinct byte interval so that the primary diagnosis
wins all ties. Distinct enclosing intervals may intentionally overlap.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReport
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition CallDiagnostic
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}
variable {f g : CallDiagnostic.Frame} {r : Issue} {chain : List Parent} {d : Detail}

variable {m : Mark} {u : Span} {rows : List Mark} {seen : List Span}

def retain (seen : List Span) : List Mark → List Mark
  | [] => []
  | m :: rest =>
    if m.area ∈ seen then retain seen rest
    else m :: retain (m.area :: seen) rest

def locations (r : Issue) := retain [] (marksFor r)

theorem retain_subset (found : m ∈ retain seen rows) : m ∈ rows := by
  induction rows generalizing seen with
  | nil => cases found
  | cons head rest ih =>
    rw [retain] at found
    split at found
    · exact .tail _ (ih found)
    rcases List.mem_cons.mp found with rfl|hit
    · exact .head _
    · exact .tail _ (ih hit)

theorem retain_iff :
    u ∈ (retain seen rows).map Mark.area ↔ u ∈ rows.map Mark.area ∧ u ∉ seen := by
  induction rows generalizing seen with
  | nil => simp [retain]
  | cons head rest ih =>
    rw [retain,List.map_cons,List.mem_cons]
    split
    · rename_i known
      rw [ih]
      by_cases eq : u = head.area
      · subst u; simp [known]
      · simp [eq]
    · rename_i fresh
      rw [List.map_cons,List.mem_cons,ih,List.mem_cons]
      by_cases eq : u = head.area
      · subst u; simp [fresh]
      · simp [eq]

theorem retain_unique (seen : List Span) (rows : List Mark) :
    ((retain seen rows).map Mark.area).Nodup := by
  induction rows generalizing seen with
  | nil => exact .nil
  | cons head rest ih =>
    rw [retain]
    split
    · exact ih _
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨fun mem => (retain_iff.mp mem).2 (.head _),ih _⟩

theorem locations_unique (r : Issue) : ((locations r).map Mark.area).Nodup :=
  retain_unique [] _

theorem locations_complete :
    u ∈ (locations r).map Mark.area ↔ u ∈ (marksFor r).map Mark.area := by
  rw [locations,retain_iff]
  simp

theorem primary (r : Issue) :
    (locations r).head? = some ⟨r.callee.path,r.label,r.primary⟩ := by
  rfl

theorem locations_valid (outcome : diagnose source accepts = .denied r)
    (mem : m ∈ locations r) : m.area.Valid source :=
  marks_valid outcome (retain_subset mem)

theorem includes_expression (h : f ∈ frames r.callers r.callee) :
    f.call ∈ (locations r).map Mark.area ∧ f.function ∈ (locations r).map Mark.area ∧
    f.argumentList ∈ (locations r).map Mark.area := by
  rw [locations_complete,locations_complete,locations_complete]
  exact ⟨List.mem_map.mpr ⟨_,marks_complete h _ (.head _),rfl⟩,
    List.mem_map.mpr ⟨_,marks_complete h _ (.tail _ (.head _)),rfl⟩,
    List.mem_map.mpr ⟨_,marks_complete h _ (.tail _ (.tail _ (.head _))),rfl⟩⟩

theorem includes_argument (h : f ∈ frames r.callers r.callee)
    (hit : f.actuals[i]? = some u) : u ∈ (locations r).map Mark.area :=
  locations_complete.mpr (List.mem_map.mpr ⟨_,marks_complete h _ (argument_mark hit),rfl⟩)

theorem includes_loop {b : Block} {after : Bool} (why : r.reason = .test i after b) :
    b.whole ∈ (locations r).map Mark.area ∧ b.condition ∈ (locations r).map Mark.area ∧
    b.update ∈ (locations r).map Mark.area := by
  rw [locations_complete,locations_complete,locations_complete,marksFor,
    Issue.primary,why,Reason.primary,extra]
  exact ⟨List.mem_map.mpr ⟨_,.tail _ (.head _),rfl⟩,
    List.mem_map.mpr ⟨_,.head _,rfl⟩,List.mem_map.mpr ⟨_,.tail _ (.tail _ (.head _)),rfl⟩⟩

end JsProof.JSCert.Source.CallReport

#print axioms JsProof.JSCert.Source.CallReport.retain_subset
#print axioms JsProof.JSCert.Source.CallReport.retain_iff
#print axioms JsProof.JSCert.Source.CallReport.retain_unique
#print axioms JsProof.JSCert.Source.CallReport.locations_unique
#print axioms JsProof.JSCert.Source.CallReport.locations_complete
#print axioms JsProof.JSCert.Source.CallReport.primary
#print axioms JsProof.JSCert.Source.CallReport.locations_valid
#print axioms JsProof.JSCert.Source.CallReport.includes_expression
#print axioms JsProof.JSCert.Source.CallReport.includes_argument
#print axioms JsProof.JSCert.Source.CallReport.includes_loop

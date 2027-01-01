import FlowTemporalMatrixStatement

/-!
Reject unsupported statement forms by construction. Prove directly
from the individual source fragments that every emitted declaration has
one of the three admitted forms. This does not assume verify succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalMatrix (Part declaration read allowed assemble)
open TemporalLex (Tokens)

def Accepts : Part → Prop
  | .declare s => allowed s = true
  | _ => True

variable {x : Part} {ts : Tokens}

theorem declared (h : declaration c ts = some x) : Accepts x := by
  unfold declaration at h
  obtain ⟨⟨s,t⟩,_,rest⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
  cases s <;> cases last <;> rfl

theorem row {ym : Bool} (h : TemporalMatrix.Parser.row ym ts = some x) : Accepts x := by
  unfold TemporalMatrix.Parser.row at h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; trivial
  · obtain ⟨ls,_,h⟩ := Assign.bind_some_iff.mp h
    cases ls <;> cases h
    trivial

theorem finishPart (h : TemporalMatrix.Parser.loops c ts = some x) : Accepts x := by
  unfold TemporalMatrix.Parser.loops at h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  cases eq : c.p.kind == CalendarYear.Kind.yearMonth <;> rw [eq] at h
  case' false => obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  all_goals
    obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨ls,_,h⟩ := Assign.bind_some_iff.mp h
    cases ls <;> cases h
    trivial

theorem read_accepted {raw : String} (h : read c raw = some x) : Accepts x := by
  unfold TemporalMatrix.read at h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  split at h
  · exact finishPart h
  · split at h
    · exact row h
    · split at h
      · cases h; trivial
      · exact declared h

variable {initial : Bool} {raw : String} {items : List Part}

theorem accepts (spelled : IteratorFragments.Spells (TemporalMatrix.read c) initial items raw) :
    ∀ q ∈ items, Accepts q := by
  induction spelled with
  | atom _ _ x h =>
    intro q hit
    have eq := List.mem_singleton.mp hit
    subst q
    exact read_accepted h
  | pair _ _ before after =>
    intro q hit
    rcases List.mem_append.mp hit with left | right
    · exact before _ left
    · exact after _ right

theorem admitted_source (accepted : ∀ q ∈ items, Accepts q)
    (assembled : assemble items = some p) : p.declarations.all allowed = true := by
  induction items generalizing p with
  | nil => cases assembled
  | cons q qs ih =>
    cases q with
    | declare s =>
      rw [assemble] at assembled
      obtain ⟨tail,rest,eq⟩ := Assign.bind_some_iff.mp assembled
      cases eq
      exact Bool.and_eq_true_iff.mpr ⟨accepted _ List.mem_cons_self,
        ih (fun q h => accepted _ (List.mem_cons_of_mem _ h)) rest⟩
    | start =>
      rw [assemble] at assembled
      obtain ⟨⟨_,_⟩,_,eq⟩ := Assign.bind_some_iff.mp assembled
      cases eq
      rfl
    | row | finish => cases assembled

theorem domain (spelled : IteratorFragments.Spells (TemporalMatrix.read c) initial items raw)
    (assembled : assemble items = some p) : p.declarations.all allowed = true :=
  admitted_source (accepts spelled) assembled

end JsProof.Test262.TemporalMatrixComposition

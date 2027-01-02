import FlowKeyedValidCommands

/-!
A passing trace for every valid probe yields the original compact
derivation. Conversely that derivation supplies recognized pieces for
all probes. Numeric slots can be reconstructed as their denoted values
without equating different internal encodings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.Segments (Test Observes Item)
open KeyedValid.Compact (Piece)
open GeneratorMeta (V)
variable {test : Segments.Test} {v : V} {choose : Choices} {g : KeyedValid.Scope} {seen : Bool}
  {pieces tail : List Piece} {parts : List String} {strict : Bool}


theorem init_unique {a b : V} {e : KeyedValid.Init}
    (first : Initialized choose g e a) (second : Initialized choose g e b) : a = b :=
  (Prod.mk.inj (Option.some.inj
    ((trace_iff.mp (init_iff.mpr first)).symm.trans (trace_iff.mp (init_iff.mpr second))))).1

theorem script_sound (ok : Runs choose g seen pieces) :
    Compact.Checked choose g seen (pieces.map Piece.raw) := by
  induction pieces generalizing g seen with
  | nil =>
    obtain ⟨_,did⟩ := ok (standard (fun _ => false) 0) standard_good
    cases (Prod.mk.inj (KeyedSchedule.finish.mp did).2).2
    exact .done
  | cons piece rest ih =>
    rcases piece with ⟨raw,item,recognized⟩
    cases item with
    | gap =>
      apply Compact.Checked.gap recognized
      apply ih
      intro p good
      obtain ⟨env,ran⟩ := ok p good
      obtain ⟨_,gap,tail⟩ := cons.mp ran
      cases (KeyedSchedule.finish.mp gap).2
      exact ⟨env,tail⟩
    | decl d =>
      obtain ⟨_,ran⟩ := ok (standard (fun _ => false) 0) standard_good
      obtain ⟨_,first,_⟩ := cons.mp ran
      obtain ⟨rfl,free,no,v,made,_⟩ := declaration.mp first
      refine Compact.Checked.decl (v := .known v) recognized free no made (ih ?_)
      intro p good
      obtain ⟨env,did⟩ := ok p good
      obtain ⟨_,start,tail⟩ := cons.mp did
      obtain ⟨_,_,_,_,other,rfl⟩ := declaration.mp start
      cases init_unique made other
      exact ⟨env,tail⟩
    | test b =>
      obtain ⟨_,ran⟩ := ok (standard (fun _ => false) 0) standard_good
      obtain ⟨_,first,_⟩ := cons.mp ran
      obtain ⟨slot,found,_⟩ := run_test.mp first
      apply Compact.Checked.test recognized found
      · apply trial_iff.mp
        intro p good
        obtain ⟨_,did⟩ := ok p good
        obtain ⟨_,start,_⟩ := cons.mp did
        obtain ⟨_,also,observed,_⟩ := run_test.mp start
        cases Option.some.inj (found.symm.trans also)
        exact observed
      · apply ih
        intro p good
        obtain ⟨env,did⟩ := ok p good
        obtain ⟨_,start,tail⟩ := cons.mp did
        obtain ⟨_,_,_,rfl⟩ := run_test.mp start
        exact ⟨env,tail⟩

theorem script_complete (ok : Compact.Checked choose g seen parts) :
    ∃ pieces : List Piece, pieces.map Piece.raw = parts ∧ Runs choose g seen pieces := by
  induction ok with
  | done =>
    exact ⟨[],rfl,fun _ _ => ⟨_,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩⟩
  | gap token _ ih =>
    obtain ⟨pieces,rfl,tail⟩ := ih
    refine ⟨⟨_,_,token⟩::pieces,rfl,?_⟩
    intro p good
    obtain ⟨env,ran⟩ := tail p good
    exact ⟨env,cons.mpr ⟨_,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩,ran⟩⟩
  | decl token free no made _ ih =>
    obtain ⟨pieces,rfl,tail⟩ := ih
    refine ⟨⟨_,_,token⟩::pieces,rfl,?_⟩
    intro p good
    obtain ⟨env,ran⟩ := tail p good
    exact ⟨env,cons.mpr ⟨_,declaration.mpr ⟨rfl,free,no,_,made,rfl⟩,ran⟩⟩
  | test token found ok _ ih =>
    obtain ⟨pieces,rfl,tail⟩ := ih
    refine ⟨⟨_,_,token⟩::pieces,rfl,?_⟩
    intro p good
    obtain ⟨env,ran⟩ := tail p good
    exact ⟨env,cons.mpr ⟨_,run_test.mpr ⟨_,found,trial_complete good ok,rfl⟩,ran⟩⟩

theorem script_iff :
    (∃ pieces : List Piece, pieces.map Piece.raw = parts ∧ Runs choose g seen pieces) ↔
      Compact.Checked choose g seen parts :=
  ⟨fun ⟨_,eq,run⟩ => eq ▸ script_sound run,script_complete⟩

end JsProof.Test262.KeyedValidComposition

import FlowKeyedValidStep

/-!
The same sequence of recognized pieces works for every numeric choice
and all probes. The supplied chunk tree retains the exact source text,
including its first-leaf and line feed convention.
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


theorem uniform (one : Runs choose g seen pieces) :
    ∀ alternative, Runs alternative g seen pieces := by
  have ok := (check_iff choose standard_good).mpr (one (standard (fun _ => false) 0) standard_good)
  exact fun alt _ good => (check_iff alt good).mp ok

def File (parts : List String) : Prop :=
  ∃ pieces : List Piece, pieces.map Piece.raw = parts ∧
    ∀ choose, Runs choose [] false pieces

theorem file_iff :
    File parts ↔ ∀ choose, Compact.Checked choose [] false parts := by
  constructor
  · rintro ⟨_,rfl,all⟩ choose
    exact script_sound (all choose)
  · intro all
    obtain ⟨xs,eq,did⟩ := script_complete (all fun _ => .nan)
    exact ⟨xs,eq,uniform did⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body parts, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Chunks.Spells true parts body ∧ File parts

theorem pass_iff {src : String} : Pass strict src ↔ Chunks.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem passBoth {src header body : String} (tree : Chunks.Chunk true body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (checked : Segments.check [] false (tree.pieces.map Piece.item) = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,body,_,congrArg (script mode) bind,comment,tree.source,tree.pieces,rfl,
    fun choose _ good => (check_iff choose good).mp checked⟩

end JsProof.Test262.KeyedValidComposition

import FlowTemporalPropertyTables

/-!
Complete Temporal metadata scripts on the frozen intrinsic tables.
Each validation is independent of the assertions in the input.
The initial read and the probe use a single requested holder and key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPropertyComposition
open Values Objects Properties
open TemporalMetadata (Observed)
open PropertyComposition (Invocation Code seq seq_iff expect_step)
open Flow.ObjectEffect (require lift normal inspect)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {o : Object} {i fn : ObjectId}
  {r : Option TemporalMetadata.Read} {site : Site} {s : Statement}
  {table : Table} {tables : Statement → Table} {p : TemporalMetadata.Program}

set_option maxHeartbeats 900000

theorem constructors_valid : valid TemporalAPI.constructors = true := by rfl

theorem methods_valid (name : String) : valid (TemporalAPI.methods name) = true := by
  unfold TemporalAPI.methods TemporalAPI.methods.match_1
  repeat' first | apply valid_branch <;> intro eq | subst name; rfl | rfl

theorem family_valid (path : List String) (key : String) :
    valid (TemporalMetadata.family path key) = true := by
  rcases path with _|⟨hd,tl⟩
  · rfl
  by_cases yes : hd = "Temporal"
  · subst hd
    rcases tl with _|⟨x,_|⟨y,rest⟩⟩
    · exact constructors_valid
    · change valid (if key = "name" ∨ key = "length" then _ else _) = true
      split
      · exact constructors_valid
      · exact methods_valid x
    · exact methods_valid x
  · unfold TemporalMetadata.family TemporalMetadata.family.match_1
    dsimp only
    rw [dite_eq_right yes]
    rfl

def File := FileFor TemporalMetadata.table

theorem check_iff : TemporalMetadata.check p = true ↔ File p := checkFor_iff

theorem file_iff : File p ↔ TemporalMetadata.Verified p :=
  verifiedFor_iff (family_valid _ _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ TemporalMetadata.parse ts = some p ∧ File p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TemporalMetadata.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Values.Source.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Values.Source.lexAll body = .ok ts) (parsed : TemporalMetadata.parse ts = some p)
    (ok : TemporalMetadata.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TemporalPropertyComposition

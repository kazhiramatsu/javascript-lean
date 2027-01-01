import FlowTemporalPropertyTables
import Test262IntlProperty

/-!
An Intl assertion can name a different intrinsic from the descriptor
test. Resolve the two sites independently. Name decoding and arity are
checked on the selected table, including the Intl namespace methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPropertyComposition
open Values Objects Properties
open TemporalPropertyComposition (Trace valid valid_branch)
open IntlProperty (table)
variable {s q : Statement} {p : IntlProperty.Program} {strict : Bool}
  {r : TemporalMetadata.Read} {first site : Site}

set_option maxHeartbeats 900000

theorem constructors_valid : valid (IntlAPI.constructors ++ IntlAPI.methods "") = true := by
  rfl

theorem methods_valid (name : String) : valid (IntlAPI.methods name) = true := by
  unfold IntlAPI.methods IntlAPI.methods.match_1
  repeat' first | apply valid_branch <;> intro eq | subst name; rfl | rfl

theorem family_valid (path : List String) (key : String) :
    valid (IntlProperty.family path key) = true := by
  rcases path with _|⟨hd,tl⟩
  · rfl
  by_cases yes : hd = "Intl"
  · subst hd
    rcases tl with _|⟨x,_|⟨y,rest⟩⟩
    · exact constructors_valid
    · change valid (if key = "name" ∨ key = "length" then _ else _) = true
      split
      · exact constructors_valid
      · exact methods_valid x
    · exact methods_valid x
  · unfold IntlProperty.family IntlProperty.family.match_1
    dsimp only
    rw [dite_eq_right yes]
    rfl

theorem observed_iff {read : Option TemporalMetadata.Read} :
    IntlProperty.observe s read = true ↔ IntlProperty.Observed s read := by
  refine ⟨IntlProperty.observed,?_⟩
  cases read with
  | none => intro _; rfl
  | some r =>
    rintro ⟨q,site,ref,hit,_,_,seen⟩
    rw [IntlProperty.observe,ref]
    dsimp only [Option.any]
    rw [hit]
    exact TemporalPropertyComposition.before_iff.mpr seen

theorem descriptor_iff :
    PropertyComposition.Universal (table s) s ↔
      TemporalMetadata.VerifiedFor table ⟨none,s⟩ := by
  have sound : valid (table s) = true := family_valid _ _
  rw [← TemporalPropertyComposition.verifiedFor_iff sound]
  unfold TemporalPropertyComposition.FileFor
  rw [TemporalPropertyComposition.universal_iff]
  constructor
  · intro ok
    refine ⟨ok,?_⟩
    obtain ⟨site,hit,_⟩ := ok
    exact ⟨site,hit,trivial⟩
  · exact And.left

theorem verified_iff : IntlProperty.check p = true ↔ IntlProperty.Verified p := by
  rw [IntlProperty.check,Bool.and_eq_true,observed_iff,
    TemporalPropertyComposition.checkFor_iff]
  exact and_congr_right fun _ =>
    TemporalPropertyComposition.verifiedFor_iff (family_valid _ _)

end JsProof.Test262.IntlPropertyComposition

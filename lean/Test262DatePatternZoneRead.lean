import Test262DatePatternZoneRun
import Test262DatePatternRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePatternZone

abbrev lexAll := DatePattern.lexAll
abbrev parse := DatePattern.read Objects.Dates.ZonePattern.localClock

def encoded (names : Int → Option (List UInt16)) : Names :=
  fun n => (names n).map (List.map UInt16.toNat)

theorem arbitrary {p} (proof : Verified p) (names : Int → Option (List UInt16))
    (host : Admitted (encoded names) p.rows) : Completed (encoded names) p :=
  proof.2 _ host

theorem excluded_names :
    ¬ Objects.Dates.ZonePattern.Name (some []) ∧ ¬ Objects.Dates.ZonePattern.Name (some [10]) ∧ ¬ Objects.Dates.ZonePattern.Name (some [13]) ∧
    ¬ Objects.Dates.ZonePattern.Name (some [8232]) ∧ ¬ Objects.Dates.ZonePattern.Name (some [8233]) := by
  exact ⟨fun h => h.1 rfl,fun h => Bool.noConfusion h.2,fun h => Bool.noConfusion h.2,
    fun h => Bool.noConfusion h.2,fun h => Bool.noConfusion h.2⟩

theorem interior : Objects.Dates.ZonePattern.Name (some [41,32,40,55296,41]) := ⟨(fun h => by cases h),rfl⟩

/-- A minimal anchored matcher shows why the host condition matters.
An omitted annotation matches. Empty parentheses and an embedded
line feed do not. -/
def shortPattern : Objects.RegExpCore.Code :=
  ⟨Objects.Dates.ZonePattern.shape (.position false) 1,1,false,false,false⟩

theorem counterexamples :
    (shortPattern.seek [] .posZero).isSome = true ∧
    shortPattern.seek [32,40,41] .posZero = none ∧
    shortPattern.seek [32,40,65,10,66,41] .posZero = none := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.DatePatternZone

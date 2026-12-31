import Test262IntlNumberLimitsRead

/-!
Compute observations from the parsed bindings. The result compares
the strings for positive and negative infinity on the same formatter.
Direct BigInt arguments enter the renderer before the overflow check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberLimits
open Values Objects


open Intl.NumberLimits (Side Spelling Decisions Magnitude Renderer Converted Wide Distinct
  Complete Compare Holds midpoint forMagnitude Cutoff)
open Intl.NumberLimits

def limits : Pair := ⟨midpoint,midpoint-1⟩
def verify (p : Program) := decide (p = ⟨limits,limits,limits,limits⟩)
def Decoded (p : Program) := ∀ r s, (p.pair r).get s = Side.value s

theorem decoded {p} (ok : verify p = true) : Decoded p := by
  have eq : p = ⟨limits,limits,limits,limits⟩ := of_decide_eq_true ok
  rw [eq]
  intro r s
  cases r <;> cases s <;> rfl

def chosen (choose : Bool) (n : Nat) :=
  Test262.Decimal.ofRatio false (option n choose) 1

def Program.convert (p : Program) (policy : Decisions) (r : Spelling) (s : Side) :=
  let n := (p.pair r).get s
  (chosen (policy r s) n).map (constrain r.negativeSign n)

theorem translates {p} (found : Decoded p) (policy : Decisions) (r : Spelling) (s : Side) :
    p.convert policy r s = some (value policy r s) := by
  rw [Program.convert,found r s]
  dsimp only [chosen]
  rw [(Test262.Decimal.ofRatio_iff ..).mpr (nearest s (policy r s))]
  rfl

def Direct (p : Program) (d : Renderer) :=
  ∀ neg, Compare d (.exact neg p.decimal.high) neg false

def Line (p : Program) (d : Renderer) (policy : Decisions) (r : Spelling) (s : Side) :=
  ∃ v, p.convert policy r s = some v ∧ Compare d v r.negativeSign s.expected

def Observed (p : Program) (d : Renderer) (policy : Decisions) :=
  Direct p d ∧ ∀ r s, Line p d policy r s

theorem bigPass {p} (found : Decoded p) {d} (sep : Distinct d) :
    Direct p d := by
  intro neg
  rw [show p.decimal.high = Side.boundary.value from found .decimal .boundary]
  exact direct sep neg

theorem line_iff {p} (found : Decoded p) (d policy r s) :
    Line p d policy r s ↔ Holds d policy r s := by
  constructor
  · rintro ⟨x,hx,passed⟩
    rw [Holds,Option.some.inj ((translates found policy r s).symm.trans hx)]
    exact passed
  · exact fun ok => ⟨_,translates found policy r s,ok⟩

theorem observed_iff {p} (found : Decoded p) {d} (sep : Distinct d) (policy : Decisions) :
    Observed p d policy ↔ Complete d policy :=
  ⟨fun ok => ⟨direct sep,fun r s => (line_iff found ..).mp (ok.2 r s)⟩,
    fun ok => ⟨bigPass found sep,fun r s => (line_iff found ..).mpr (ok.2 r s)⟩⟩

structure Conditional (p : Program) (d : Renderer) : Prop where
  bigints : Direct p d
  calls : ∀ policy, Observed p d policy ↔ ∀ r s, policy r s = s.expected
  fixed : ∀ pick, Observed p d (forMagnitude pick) ↔
    pick midpoint = true ∧ pick (midpoint-1) = false
  exactPass : Observed p d (forMagnitude exactEdge)
  allLow : ¬Line p d (forMagnitude (fun _ => false)) .decimal .boundary
  allHigh : Line p d (forMagnitude (fun _ => true)) .decimal .boundary ∧
    ¬Line p d (forMagnitude (fun _ => true)) .decimal .below

theorem conditional {p} (found : Decoded p) {d} (sep : Distinct d) : Conditional p d :=
  ⟨bigPass found sep,
    fun policy => (observed_iff found sep policy).trans (complete_iff sep policy),
    fun pick => (observed_iff found sep _).trans (consistent_iff sep pick),
    (observed_iff found sep _).mpr (matchesExact sep),
    fun ok => lowFails sep ((line_iff found ..).mp ok),
    (line_iff found ..).mpr (highFails sep).1,fun bad => (highFails sep).2 ((line_iff found ..).mp bad)⟩

end JsProof.Test262.IntlNumberLimits

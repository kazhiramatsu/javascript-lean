import ObjectIntlTemporalOverlapRequest

/-!
The observer contract assumes a stable English rendering of a
projection and three strict size comparisons. It specifies no concrete
formatted text. The full operational outcome can only be normal or a
TypeError due to absent matching fields in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalOverlap
open Values (Text)

structure Data where
  display : Request → Text

def Shorter (d : Data) : Prop :=
  (d.display yearMonthRequest).length < (d.display (full .short)).length ∧
  (d.display monthDayRequest).length < (d.display (full .short)).length ∧
  (d.display unzonedRequest).length < (d.display (full .long)).length

theorem smaller {x y} {d : Data} (ok : Shorter d) (diff : contrast x y) :
    (d.display x).length < (d.display y).length := by
  rcases diff with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2

def run (d : Data) (s : Setting) (k : Subject) : Completion Text :=
  match target s k with
  | none => .typeError
  | some x => .normal (d.display x)

theorem raises (d : Data) (s : Setting) (k : Subject) :
    run d s k = .typeError ↔ project s k = none := by
  unfold run target
  cases project s k with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some _ => constructor <;> intro h <;> cases h

inductive Check where
  | throws
  | compare (same : Bool) (r : Reference)
  deriving Repr, Lean.ToExpr, DecidableEq

def forecast (s : Setting) (k : Subject) : Check :=
  match target s k with
  | none => .throws
  | some a => .compare (decide (a = (reference s k).point)) (reference s k)

def Accept (d : Data) (outcome : Completion Text) : Check → Prop
  | .throws => outcome = .typeError
  | .compare b r => ∃ x, outcome = .normal x ∧ (x = d.display r.point ↔ b = true)

theorem accepts (s k) (d : Data) (ok : Shorter d) :
    Accept d (run d s k) (forecast s k) := by
  unfold run forecast
  rcases complete s k with error|same|⟨a,hit,sep⟩
  · rw [error];rfl
  · rw [same]
    refine ⟨_,rfl,?_⟩
    rw [decide_eq_true_eq]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [hit]
    refine ⟨_,rfl,?_⟩
    rw [decide_eq_true_eq]
    constructor
    · intro eq
      have lt := smaller ok sep
      rw [eq] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
    · exact congrArg d.display

def sections : List Setting := [.short,.year,.day,.long,.hour,.combined]
def arguments : List Subject :=
  [.instant,.plain .dateTime,.plain .date,.plain .yearMonth,.plain .monthDay,.plain .time]
def schedule := sections.flatMap fun s => arguments.map fun k => (s,k)
def predictions := schedule.map fun p => forecast p.1 p.2

end JsProof.Objects.Intl.TemporalOverlap

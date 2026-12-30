import ObjectIntlDurationLatin

/-!
Normalize number operations in nonnegative component expressions. Preserve the exact amount, unit/display choice, visible digits and any unit precision. Decimal formatting has no unit plural selection. Both automatic and disabled grouping give a single short group.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Cells
open Values (Text)

structure Call where
  amount : Int
  standalone : Option (Text × Styles.Form)
  unitPrecision : Option (Nat × Nat)
  body : Round.Body
  deriving DecidableEq, Repr

def canonical (n : NumberCall) : Call :=
  ⟨n.amount,n.standalone,if n.withGrouping then n.precision else none,Latin.digits n⟩

def supported (n : NumberCall) :=
  !n.negativeZero && decide (0 ≤ n.amount ∧ (Latin.limits n).low ≤ (Latin.limits n).high ∧
    (Latin.limits n).high ≤ 9 ∧ (Latin.digits n).whole.length ≤ 3) && (Latin.digits n).wellFormed

structure Layout (n : NumberCall) : Prop where
  positive : 0 ≤ n.amount
  sign : ∀ d, Latin.sign d n = []
  bounds : (Latin.limits n).low ≤ (Latin.limits n).high ∧ (Latin.limits n).high ≤ 9
  rounding : Round.Fixed (Latin.direction n) (Latin.input n) (Latin.limits n) 1 (Latin.raw n)
  exactDigits : (Latin.digits n).WellFormed
  grouping : ∀ m width,
    GroupDigits.groups m width (Latin.digits n).whole = [(Latin.digits n).whole]

theorem plain {xs : Text} (short : xs.length ≤ 3) (m width) :
    GroupDigits.groups m width xs = [xs] := by
  have four : ¬4 ≤ xs.length := Nat.not_le_of_lt (Nat.lt_succ_of_le short)
  have five : ¬5 ≤ xs.length := Nat.not_le_of_lt (Nat.lt_succ_of_le (Nat.le_succ_of_le short))
  unfold GroupDigits.groups
  cases m
  · rfl
  · rw [GroupDigits.enabled,decide_eq_false four];rfl
  · rw [GroupDigits.enabled,decide_eq_false four];rfl
  · rw [GroupDigits.enabled,decide_eq_false five];rfl

theorem layout {n} (ok : supported n = true) : Layout n := by
  rw [supported,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨sign,pos,lo,hi,short⟩,typed⟩ := ok
  refine ⟨pos,?_,⟨lo,hi⟩,Round.fixedDone _ _ _ (Nat.succ_pos _),Round.Body.sound typed,
    plain short⟩
  intro d
  rw [Latin.sign,Latin.input,sign,decide_eq_false (Int.not_lt_of_ge pos)]
  cases n.hideSign <;> rfl

inductive Token where
  | literal (s : Text)
  | number (unitName : Text) (x : Call)
  deriving DecidableEq, Repr

def token : Piece → Token
  | .separator s => .literal s
  | .number n => .number n.unit (canonical n)

def accepted : Piece → Bool
  | .separator _ => true
  | .number n => supported n

def ready (p : Plan) := p.blocks.all (fun block => block.all accepted)

def Ready (p : Plan) : Prop := ∀ g ∈ p.blocks, ∀ n, Piece.number n ∈ g → Layout n

theorem prepared {p} (ok : ready p = true) : Ready p := by
  intro g hit n member
  have row := (Values.checked_all _ _).mp ok g hit
  exact layout ((Values.checked_all _ _).mp row _ member)

structure Data where
  partition : Call → List NumberPart
  nonempty : ∀ c, partition c ≠ []
  patterns : Styles.Form → ListParts.Select

def env (d : Data) : Environment := ⟨d.partition ∘ canonical,fun n => d.nonempty (canonical n),d.patterns⟩

def emit (d : Data) : Token → Bucket
  | .literal s => [literal s]
  | .number name x => (d.partition x).map fun z => ⟨z.kind,z.value,some name⟩

def view (p : Plan) := p.blocks.map (List.map token)

theorem issued (d : Data) (p : Plan) :
    buckets (env d) p = (view p).map (List.flatMap (emit d)) := by
  rw [buckets,view,List.map_map]
  apply same_map
  intro g
  induction g with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [Function.comp]
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    have eq : write (env d) x = emit d (token x) := by cases x <;> rfl
    rw [eq,ih]
    rfl

end Cells

end JsProof.Objects.Intl.Duration.Render

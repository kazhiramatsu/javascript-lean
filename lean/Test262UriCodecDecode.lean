import Test262UriCodecCases

/-!
A direct evaluator and independent step relation for Decode. A sequence of raw UTF-16 units is preserved, including an unpaired surrogate. Valid fuel never runs out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriCodec
open JsProof.Values

inductive Result where
  | normal (text : Text)
  | uriError
  deriving Repr,DecidableEq,Lean.ToExpr

def prepend (front : Text) : Result → Result
  | .normal text => .normal (front ++ text)
  | .uriError => .uriError

/-- The outer Option retains resource exhaustion separately from URIError. -/
def scan (m : Mode) : Nat → Text → Option Result
  | 0,[] => some (.normal [])
  | 0,_::_ => none
  | _+1,[] => some (.normal [])
  | n+1,u::s =>
    if u = 37 then
      match escaped m s with
      | none => some .uriError
      | some (part,rest) => (scan m n rest).map (prepend part)
    else (scan m n s).map (prepend [u])

inductive Decodes (m : Mode) : Text → Result → Prop where
  | done : Decodes m [] (.normal [])
  | unit (raw : u ≠ 37) (more : Decodes m s r) : Decodes m (u::s) (prepend [u] r)
  | fail (bad : Malformed s) : Decodes m (37::s) .uriError
  | escape (ok : Escapes m s part rest) (more : Decodes m rest r) :
      Decodes m (37::s) (prepend part r)

theorem Decodes.bounded (run : Decodes m s r) (enough : s.length ≤ fuel) :
    scan m fuel s = some r := by
  induction run generalizing fuel with
  | done => cases fuel <;> rfl
  | unit raw _ ih =>
    cases fuel with
    | zero => cases enough
    | succ n =>
      rw [scan,ite_eq_right raw,ih (Nat.le_of_succ_le_succ enough)]
      rfl
  | fail bad =>
    cases fuel with
    | zero => cases enough
    | succ n =>
      rw [scan,ite_eq_left rfl,bad.reject m]
  | escape ok _ ih =>
    cases fuel with
    | zero => cases enough
    | succ n =>
      rw [scan,ite_eq_left rfl,ok.value]
      dsimp only
      rw [ih (Nat.le_trans ok.progress (Nat.le_of_succ_le_succ enough))]
      rfl

theorem Decodes.unique (a : Decodes m s r) (b : Decodes m s other) : r = other :=
  Option.some.inj ((a.bounded (Nat.le_refl _)).symm.trans (b.bounded (Nat.le_refl _)))

theorem exists_result (m : Mode) (s : Text) (fuel : Nat) (enough : s.length ≤ fuel) :
    ∃ r, Decodes m s r := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨_,.done⟩
    | cons => cases enough
  | succ n ih =>
    cases s with
    | nil => exact ⟨_,.done⟩
    | cons u s =>
      have smaller := Nat.le_of_succ_le_succ enough
      cases decEq u 37 with
      | isFalse no =>
        obtain ⟨r,more⟩ := ih s smaller
        exact ⟨_,.unit no more⟩
      | isTrue yes =>
        cases yes
        rcases classified m s with bad|⟨part,rest,hit⟩
        · exact ⟨_,.fail bad⟩
        · obtain ⟨r,more⟩ := ih rest (Nat.le_trans hit.progress smaller)
          exact ⟨_,.escape hit more⟩

def decode (m : Mode) (s : Text) := scan m s.length s

theorem total (m : Mode) (s : Text) : ∃ r, decode m s = some r := by
  obtain ⟨r,run⟩ := exists_result m s s.length (Nat.le_refl _)
  exact ⟨r,run.bounded (Nat.le_refl _)⟩

theorem decode_iff : decode m s = some r ↔ Decodes m s r := by
  refine ⟨?_,fun h => h.bounded (Nat.le_refl _)⟩
  intro eq
  obtain ⟨_,run⟩ := exists_result m s s.length (Nat.le_refl _)
  cases Option.some.inj ((run.bounded (Nat.le_refl _)).symm.trans eq)
  exact run

theorem Decodes.raw (ok : Decodes m s r) (unescaped : ∀ u ∈ s, u ≠ 37) : r = .normal s := by
  induction ok with
  | done => rfl
  | unit _ _ ih =>
    rw [ih (fun u mem => unescaped u (.tail _ mem))]
    rfl
  | fail | escape => exact False.elim (unescaped 37 (.head _) rfl)

end JsProof.Test262.UriCodec

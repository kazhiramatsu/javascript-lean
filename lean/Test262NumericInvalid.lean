import Test262NumericForbidden

/-! Missing parses give NaN independently of the magnitude of the
digits surrounding the invalid unit. There is no assumption that a
decimal or an exponent would fit the rounding budget. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.NumericText.Invalid
open Values
variable {s : Text}

theorem power_none (bad : Excluded u) (hit : u ∈ s) : power s = none := by
  cases s with
  | nil => cases hit
  | cons c cs =>
    by_cases upper : c = 69
    · subst c
      have stop := unfinished bad.digit10 (unsigned bad (tail bad.upper hit)) 0 0
      obtain ⟨neg,t,eq⟩ : ∃ neg t, sign cs = (neg,t) := ⟨_,_,rfl⟩
      rw [power.eq_2,eq]
      rw [eq] at stop
      dsimp only at stop ⊢
      rw [stop,Bool.and_false];rfl
    by_cases lower : c = 101
    · subst c
      have stop := unfinished bad.digit10 (unsigned bad (tail bad.lower hit)) 0 0
      obtain ⟨neg,t,eq⟩ : ∃ neg t, sign cs = (neg,t) := ⟨_,_,rfl⟩
      rw [power.eq_3,eq]
      rw [eq] at stop
      dsimp only at stop ⊢
      rw [stop,Bool.and_false];rfl
    exact power.eq_4 _ (List.cons_ne_nil _ _) (fun _ eq => upper (List.cons.inj eq).1)
      (fun _ eq => lower (List.cons.inj eq).1)

def fraction (v : Nat) : Text → Digits
  | 46 :: xs => scan 10 v 0 xs
  | xs => ⟨v,0,xs⟩

theorem fraction_keeps (bad : Excluded u) (hit : u ∈ s) (v : Nat) :
    u ∈ (fraction v s).rest := by
  cases s with
  | nil => cases hit
  | cons c cs =>
    by_cases dot : c = 46
    · subst c
      exact (scan_complete 10 v 0 cs).retains bad.digit10 (tail bad.dot hit)
    rw [fraction.eq_2 _ _ (fun _ eq => dot (List.cons.inj eq).1)]
    exact hit

theorem no_exponent (b : Prop) [Decidable b] (f : Int → Option Literal) :
    (do guard b; let e ← (none : Option Int); f e) = none := by
  by_cases test : b
  · simp only [guard,test]; rfl
  · simp only [guard,test]; rfl

theorem decimal_none (bad : Excluded u) (hit : u ∈ s) : decimal s = none := by
  have keep := unsigned bad hit
  cases read : sign s with
  | mk neg body =>
    rw [read] at keep
    change u ∈ body at keep
    have no := not_infinity bad keep
    have digitStop := (scan_complete 10 0 0 body).retains bad.digit10 keep
    have miss := power_none bad (fraction_keeps bad digitStop (scan 10 0 0 body).value)
    rw [decimal.eq_1,read]
    dsimp only
    unfold infinity at no
    rw [no,ite_eq_right (by decide : ¬false = true)]
    erw [miss]
    apply no_exponent

theorem parse_none (bad : Excluded u) (hit : u ∈ s) : parse s = none := by
  have nonempty : s ≠ [] := fun eq => List.not_mem_nil (eq ▸ hit : u ∈ ([] : Text))
  cases s with
  | nil => cases hit
  | cons c cs =>
    by_cases zero : c = 48
    · subst c
      have inside := tail bad.zero hit
      cases cs with
      | nil => cases inside
      | cons x xs =>
        have keep (member : x ∈ ([88,120,66,98,79,111] : Text)) : u ∈ xs :=
          tail (fun eq => bad.prefixes (eq.symm ▸ member)) inside
        by_cases a : x = 88
        · subst x; exact integer_none bad.digit16 (keep (.head _))
        by_cases b : x = 120
        · subst x; exact integer_none bad.digit16 (keep (.tail _ (.head _)))
        by_cases d : x = 66
        · subst x; exact integer_none bad.digit2 (keep (.tail _ (.tail _ (.head _))))
        by_cases e : x = 98
        · subst x; exact integer_none bad.digit2 (keep (.tail _ (.tail _ (.tail _ (.head _)))))
        by_cases f : x = 79
        · subst x; exact integer_none bad.digit8 (keep (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        by_cases g : x = 111
        · subst x; exact integer_none bad.digit8
            (keep (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        rw [parse.eq_8 _ nonempty]
        · exact decimal_none bad hit
        all_goals intro ys eq; exact (by assumption : x ≠ _) (List.cons.inj (List.cons.inj eq).2).1
    rw [parse.eq_8 _ nonempty]
    · exact decimal_none bad hit
    all_goals intro ys eq; exact zero (List.cons.inj eq).1

theorem number (bad : Excluded u) (hit : u ∈ s) (budget : s.length ≤ 1024) :
    toNumber s = some .nan :=
  (invalid_iff s).mpr ⟨budget,parse_none bad (trimmed bad hit)⟩

end JsProof.Test262.NumericText.Invalid

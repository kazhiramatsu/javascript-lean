import ObjectTemporalTimeDesignatorParse

/-!
Turn the syntactic guard into disjoint semantic evidence. An overlap
has a valid clock as well as a competing calendar parse. A marked time
does not consult either of the competing parses.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.TimeDesignator
open Values (Number Text)

def marked : Text → Bool
  | 84::_ | 116::_ => true
  | _ => false

def unmark : Text → Text
  | 84::s | 116::s => s
  | s => s

def wall (body : Text) := time (unmark body)

structure Clock (body : Text) (t : Time) : Prop where
  read : ∃ rest off, ISO.clock true (unmark body) = some (t,rest) ∧
    ISO.offset rest = some off ∧ off ≠ .utc
  valid : t.valid = true

def filterClock (v : Option (Time × Text)) := do
  let (q,left) ← v
  guard q.valid
  return (q,left)

theorem filtered {v t rest} (eq : filterClock v = some (t,rest)) : t.valid = true := by
  cases v with
  | none => cases eq
  | some p =>
    obtain ⟨q,z⟩ := p
    change (guard (q.valid = true) >>= fun _ => some (q,z)) = some (t,rest) at eq
    by_cases ok : q.valid = true
    · rw [guard,ite_eq_left ok] at eq
      cases eq
      exact ok
    · rw [guard,ite_eq_right ok] at eq
      cases eq

theorem read_valid {body t rest} (eq : ISO.clock true body = some (t,rest)) : t.valid = true := by
  unfold ISO.clock at eq
  cases h : ISO.two body with
  | none => rw [h] at eq; cases eq
  | some p =>
    obtain ⟨hh,ts⟩ := p
    rw [h] at eq
    have decomp : ∀ us : Text,
        ((match us with
          | 58::more => filterClock (ISO.minute true true hh more)
          | _ => if us.head?.any ISO.decimal then filterClock (ISO.minute true false hh us)
              else filterClock (some ({hour := hh},us))) = some (t,rest)) → t.valid = true := by
      intro us
      match us with
      | 58::more => exact filtered (v := ISO.minute true true hh more)
      | us =>
        intro result
        split at result
        · next more => exact filtered (v := ISO.minute true true hh more) result
        · split at result <;> exact filtered result
    apply decomp ts
    exact eq

theorem clock {body t} (hit : wall body = some t) : Clock body t := by
  unfold wall time at hit
  cases h : ISO.clock true (unmark body) with
  | none => rw [h] at hit; cases hit
  | some p =>
    obtain ⟨q,rest⟩ := p
    rw [h] at hit
    cases eq : ISO.offset rest with
    | none => simp only [bind,Option.bind,eq] at hit; cases hit
    | some off =>
      simp only [bind,Option.bind,eq] at hit
      change (guard (off ≠ .utc) >>= fun _ => some q) = some t at hit
      by_cases ne : off ≠ .utc
      · rw [guard,ite_eq_left ne] at hit
        cases hit
        exact ⟨⟨rest,off,h,eq,ne⟩,read_valid h⟩
      · rw [guard,ite_eq_right ne] at hit
        cases hit

def conflict (body : Text) := !marked body && ambiguous body

inductive Derivation (s : Text) : Verdict → Prop where
  | needsTime {d} : ISO.date s = some (d,[]) → Derivation s (.bad .dateOnly)
  | separator {xs} : s = 32::xs → Derivation s (.bad .space)
  | denied {t} : tailOK (tail s) = true → Clock (core s) t → marked (core s) = false →
      (∃ d, asMonthDay (core s) = some d) ∨ (∃ ym, asYearMonth (core s) = some ym) →
      Derivation s (.bad .overlap)
  | accepted {t} : tailOK (tail s) = true → Clock (core s) t →
      (marked (core s) = true ∨ (asMonthDay (core s) = none ∧ asYearMonth (core s) = none)) →
      Derivation s (.ok t)

theorem denied {body} (h : conflict body = true) :
    marked body = false ∧ ((∃ d, asMonthDay body = some d) ∨ (∃ ym, asYearMonth body = some ym)) := by
  rw [conflict,Bool.and_eq_true,Bool.not_eq_true',ambiguous,Bool.or_eq_true] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with m|y
  · cases e : asMonthDay body with
    | none => rw [e] at m; cases m
    | some d => exact .inl ⟨d,rfl⟩
  · cases e : asYearMonth body with
    | none => rw [e] at y; cases y
    | some d => exact .inr ⟨d,rfl⟩

theorem unique {body} (h : conflict body = false) :
    marked body = true ∨ (asMonthDay body = none ∧ asYearMonth body = none) := by
  cases k : marked body with
  | true => exact .inl rfl
  | false =>
    right
    cases m : asMonthDay body <;> cases y : asYearMonth body <;>
      rw [conflict,ambiguous,k,m,y] at h <;> first | exact ⟨rfl,rfl⟩ | cases h

end JsProof.Objects.Temporal.TimeDesignator

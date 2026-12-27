import Test262AsyncPatternThrowAbrupt

/-!
Rest elements collect values until completion. Failure after n normal
steps is independent of any sufficiently large execution bound. A throw
from advancing the iterator is distinct from a later binding failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Cursor step readItem bindItems collect BindValue
  normal_bind abrupt_bind close protected_throw)

inductive FailedPull : Cursor → Store → Nat → Runtime.Error → Store → Prop where
  | first : (step true c).run s = some (.error e,t) → FailedPull c s 0 e t
  | next : (step true c).run s = some (.ok (some (v,d)),u) → FailedPull d u n e t →
      FailedPull c s (n+1) e t

theorem collect_failed_iff {fuel : Nat} {c : Cursor} {s t : Store} {e : Runtime.Error} :
    (collect fuel c).run s = some (.error e,t) ↔
    ∃ n, n < fuel ∧ FailedPull c s n e t := by
  induction fuel generalizing c s with
  | zero =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | succ fuel ih =>
    rw [collect,abrupt_iff]
    constructor
    · rintro (bad|⟨result,u,first,more⟩)
      · exact ⟨0,Nat.zero_lt_succ _,.first bad⟩
      · cases result with
        | none => cases more
        | some pair =>
          rcases pair with ⟨v,d⟩
          rcases abrupt_iff.mp more with next|⟨_,_,_,bad⟩
          · obtain ⟨n,bound,tail⟩ := ih.mp next
            exact ⟨n+1,Nat.succ_lt_succ bound,.next first tail⟩
          · cases bad
    · rintro ⟨n,bound,failed⟩
      cases failed with
      | first bad => exact .inl bad
      | next first tail =>
        refine .inr ⟨_,_,first,?_⟩
        exact abrupt_iff.mpr (.inl (ih.mpr ⟨_,Nat.lt_of_succ_lt_succ bound,tail⟩))

theorem FailedPull.unique {c : Cursor} {s t u : Store} {n m : Nat} {e d : Runtime.Error}
    (h : FailedPull c s n e t) (other : FailedPull c s m d u) :
    n = m ∧ e = d ∧ t = u := by
  induction h generalizing m with
  | first bad =>
    cases other with
    | first later => cases bad.symm.trans later; exact ⟨rfl,rfl,rfl⟩
    | next later _ => cases bad.symm.trans later
  | next head _ ih =>
    cases other with
    | first later => cases head.symm.trans later
    | next later rest =>
      cases head.symm.trans later
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

theorem FailedPull.bound {c : Cursor} {s t : Store} {n fuel : Nat} {e : Runtime.Error}
    (h : FailedPull c s n e t) :
    (collect fuel c).run s = some (.error e,t) ↔ n < fuel := by
  rw [collect_failed_iff]
  constructor
  · rintro ⟨m,lt,other⟩
    rw [(h.unique other).1]
    exact lt
  · exact fun lt => ⟨n,lt,h⟩

theorem next_abrupt {c : Cursor} {s t : Store} {e : Runtime.Error} {read : Bool}
    (bad : (step read c).run s = some (.error e,t)) :
    (readItem read c).run s = some (.error e,t) := by
  rw [readItem]
  exact abrupt_bind bad _

theorem element_abrupt {c : Cursor} {s t : Store} {e : Runtime.Error}
    (bad : (step true c).run s = some (.error e,t)) (bind : BindValue) (x : String)
    (later : List Destructuring.Pattern) :
    (bindItems bind (.bind x :: later) c).run s = some (.error e,t) := by
  change (readItem true c >>= fun pair => match pair with
    | (value,d) => Destructuring.protect d (bind (.bind x) value) (bindItems bind later d)).run s = _
  exact abrupt_bind (next_abrupt bad) _

theorem elision_abrupt {c : Cursor} {s t : Store} {e : Runtime.Error}
    (bad : (step false c).run s = some (.error e,t)) (bind : BindValue)
    (later : List Destructuring.Pattern) :
    (bindItems bind (.hole :: later) c).run s = some (.error e,t) := by
  rw [bindItems]
  exact abrupt_bind (next_abrupt bad) _

theorem bind_abrupt_closes {c next : Cursor} {s u t final : Store} {e : Runtime.Error}
    {out : Except Runtime.Error Unit} {v : Val} {bind : BindValue} {x : String}
    (pulled : (readItem true c).run s = some (.ok (v,next),u))
    (bad : (bind (.bind x) v).run u = some (.error e,t))
    (closed : (close next).run t = some (out,final)) (later : List Destructuring.Pattern) :
    (bindItems bind (.bind x :: later) c).run s = some (.error e,final) := by
  change (readItem true c >>= fun pair => match pair with
    | (value,d) => Destructuring.protect d (bind (.bind x) value) (bindItems bind later d)).run s = _
  rw [normal_bind pulled]
  exact protected_throw bad closed _

end JsProof.Test262.AsyncPatternThrow

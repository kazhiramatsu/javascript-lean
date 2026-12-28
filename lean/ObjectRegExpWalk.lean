import ObjectRegExpContext

/-! The search policy takes a forward matcher, already closed
over the original text. Retries retain that closure and start with
new empty registers. The walk agrees with the ordinary search on
every RegExpCore code, including sticky failures and empty matches. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text)
open RegExpCore (Matcher Forward Cursor Before Hit Code initial)

def walk (m : Matcher) (sticky : Bool) (i : Nat) (s : Text) : Option Hit :=
  match m (initial i s) some with
  | some y => some ⟨initial i s,y⟩
  | none =>
    match s with
    | [] => none
    | _ :: tail => if sticky then none else walk m sticky (i+1) tail

inductive Tried (m : Matcher) (sticky : Bool) : Nat → Text → Option Hit → Prop where
  | found : m (initial i s) some = some y → Tried m sticky i s (some ⟨initial i s,y⟩)
  | final : m (initial i []) some = none → Tried m sticky i [] none
  | blocked : m (initial i (u :: s)) some = none → sticky = true →
      Tried m sticky i (u :: s) none
  | retry : m (initial i (u :: s)) some = none → sticky = false →
      Tried m sticky (i+1) s r → Tried m sticky i (u :: s) r

variable {m : Matcher} {sticky : Bool} {i j : Nat} {s : Text} {r : Option Hit} {a : Hit}

theorem walk_iff : walk m sticky i s = r ↔ Tried m sticky i s r := by
  constructor
  · intro eq;subst r
    induction s generalizing i with
    | nil =>
      rw [walk]
      cases done : m (initial i []) some with
      | some => exact .found done
      | none => exact .final done
    | cons u s ih =>
      rw [walk]
      cases done : m (initial i (u :: s)) some with
      | some => exact .found done
      | none =>
        cases sticky with
        | true => exact .blocked done rfl
        | false => exact .retry done rfl ih
  · intro ok
    induction ok with
    | found hit => rw [walk.eq_def,hit]
    | final miss => rw [walk,miss]
    | blocked miss on => rw [walk,miss,on];rfl
    | retry miss off _ ih => rw [off] at ih;rw [walk,miss,off];exact ih

theorem Tried.earlier (ok : Tried m sticky i s (some a)) (lower : i ≤ j)
    (upper : j < a.start.index) : m (initial j (s.drop (j-i))) some = none := by
  generalize eq : some a = r at ok
  induction ok with
  | found => cases eq;exact False.elim (Nat.not_lt_of_le lower upper)
  | final | blocked => cases eq
  | @retry b u t r miss _ _ ih =>
    cases Nat.eq_or_lt_of_le lower with
    | inl same => subst j;rw [Nat.sub_self];exact miss
    | inr less =>
      have step : j-b = j-(b+1)+1 := by
        have h := Nat.sub_add_cancel less
        exact Nat.sub_eq_of_eq_add (by rw [Nat.add_assoc,Nat.add_comm 1];exact h.symm)
      rw [step,List.drop_succ_cons]
      exact ih less eq

theorem Tried.bounds (ok : Tried m sticky i s (some a)) (fwd : Forward m) :
    i ≤ a.start.index ∧ Before a.start a.stop ∧ a.stop.index + a.stop.rest.length = i+s.length := by
  generalize eq : some a = r at ok
  induction ok with
  | found hit =>
    cases eq
    obtain ⟨y,before,same⟩ := fwd.success _ _ _ hit
    cases same
    exact ⟨Nat.le_refl _,before,before.bounded.2⟩
  | final | blocked => cases eq
  | @retry j u t r _ _ _ ih =>
    obtain ⟨low,before,total⟩ := ih eq
    exact ⟨Nat.le_trans (Nat.le_succ _) low,before,
      by rw [total,List.length_cons,Nat.succ_add,Nat.add_succ]⟩

theorem standard (p : Code) (i : Nat) (s : Text) :
    walk (RegExpCore.compile p.fold p.pattern) p.sticky i s = RegExpCore.scan p i s := by
  have ok := RegExpCore.scanned p i s
  apply walk_iff.mpr
  generalize RegExpCore.scan p i s = r at ok ⊢
  induction ok with
  | found hit => exact .found hit
  | exhausted miss => exact .final miss
  | blocked miss sticky => exact .blocked miss sticky
  | retry miss off _ ih => exact .retry miss off ih

end JsProof.Objects.RegExpContext

import ObjectRegExpPassageBlock

/-! The segmented walk induces exactly the sequence of global
RegExpBuiltinExec selections, including the final failing call. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPassage
open Values (Text)
open RegExpCore (Code Hit Scanned)
open ArraySearch (limit)

inductive Trace (p : Code) (s : Text) : Nat → Nat → Prop
  | done : p.Selected s (.ofNat i) none → Trace p s i 0
  | next : p.Selected s (.ofNat i) (some a) → i < a.stop.index →
      a.stop.index ≤ s.length → Trace p s a.stop.index n → Trace p s i (n+1)

variable {s : Text} {p : Code} {i n m : Nat} {a : Hit}

theorem scanned_rest (ok : Scanned p i s (some a)) :
    s.drop (a.stop.index-i) = a.stop.rest := by
  generalize eq : some a = r at ok
  induction ok with
  | found hit => cases eq;exact suffix (RegExpCore.matched hit)
  | exhausted | blocked => cases eq
  | @retry j u t r _ _ more ih =>
    subst r
    obtain ⟨start,found,_⟩ := more.bounds
    have less := Nat.le_trans start found.bounded.1
    have sub : a.stop.index-j = a.stop.index-(j+1)+1 := Nat.sub_eq_of_eq_add
      (by rw [Nat.add_assoc,Nat.add_comm 1];exact (Nat.sub_add_cancel less).symm)
    rw [sub,List.drop_succ_cons]
    exact ih rfl

theorem selected (small : s.length ≤ limit) (pos : i ≤ s.length)
    (stateful : p.global = true) (scan : Scanned p i (s.drop i) r) :
    p.Selected s (.ofNat i) r := by
  have first : p.start (.ofNat i) = i := by
    unfold Code.start Code.stateful
    rw [stateful]
    exact ArraySearch.length_nat (Nat.le_trans pos small)
  unfold Code.Selected
  dsimp only
  rw [first,ite_eq_left pos]
  exact scan

theorem complete (small : s.length ≤ limit) (pos : i ≤ s.length) (stateful : p.global = true)
    (free : p.sticky = false) (ok : Walk p i (s.drop i) n) : Trace p s i n := by
  induction n generalizing i with
  | zero =>
    cases ok.first free with
    | done scan => exact .done (selected small pos stateful scan)
  | succ n ih =>
    cases ok.first free with
    | next scan less more =>
      have seen := selected small pos stateful scan
      have bound := RegExpCore.bounded seen
      have rest := scanned_rest scan
      rw [List.drop_drop,Nat.add_sub_cancel' (Nat.le_of_lt less)] at rest
      refine .next seen less bound (ih bound ?_)
      rw [rest]
      exact more

theorem Trace.unique (l : Trace p s i n) (r : Trace p s i m) : n = m := by
  induction l generalizing m with
  | done no =>
    cases r with
    | done => rfl
    | next yes => cases (RegExpCore.seek_iff.mpr no).symm.trans (RegExpCore.seek_iff.mpr yes)
  | next first _ _ _ ih =>
    cases r with
    | done no => cases (RegExpCore.seek_iff.mpr no).symm.trans (RegExpCore.seek_iff.mpr first)
    | next other _ _ tail =>
      cases Option.some.inj ((RegExpCore.seek_iff.mpr first).symm.trans
        (RegExpCore.seek_iff.mpr other))
      exact congrArg Nat.succ (ih tail)

end JsProof.Objects.RegExpPassage

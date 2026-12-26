import Test262Lex

/- Each accepted decimal restores exactly one placeholder. Every
   unaffected M2 token retains its content, offset and line flag. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Lex

inductive Restored : List Slot → Values.Source.Tokens → Tokens → Prop where
  | plain (ts : Values.Source.Tokens) : Restored [] ts (ts.map fromToken)
  | keep {t : Values.Source.Token} {s : Slot} :
      t.pos < s.pos → Restored (s :: ss) ts xs →
      Restored (s :: ss) (t :: ts) (fromToken t :: xs)
  | emit {s : Slot} {t : Values.Source.Token} :
      t.pos = s.pos + 1 → t.kind = .decimal 0 → Restored ss ts xs →
      Restored (s :: ss) (t :: ts) (s.emit t.line :: xs)

variable {slots : List Slot} {ts : Values.Source.Tokens} {xs : Tokens}

theorem Restored.length (h : Restored slots ts xs) : xs.length = ts.length := by
  induction h with
  | plain => exact List.length_map _
  | keep _ _ ih | emit _ _ _ ih => rw [List.length_cons,List.length_cons,ih]

def entry (t : Token) : Option Slot :=
  match t.kind with
  | .fraction c e => some ⟨t.pos,c,e⟩
  | _ => none

theorem entry_old (t : Values.Source.Token) : entry (fromToken t) = none := by
  cases t with
  | mk k => cases k <;> rfl

theorem Restored.entries (h : Restored slots ts xs) : xs.filterMap entry = slots := by
  induction h with
  | plain ts =>
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons,List.filterMap_cons,entry_old]; exact ih
  | keep _ _ ih => rw [List.filterMap_cons,entry_old]; exact ih
  | emit _ _ _ ih =>
    rw [List.filterMap_cons]
    exact congrArg (List.cons _) ih

theorem restore_plain (ts : Values.Source.Tokens) : restore [] ts = .ok (ts.map fromToken) := by
  cases ts <;> rfl

private theorem emitted {a : Result Tokens} {t : Token}
    (ok : (do return t :: (← a) : Result Tokens) = .ok xs) : ∃ ys, a = .ok ys ∧ xs = t :: ys := by
  cases a with
  | error => cases ok
  | ok ys => cases ok; exact ⟨ys,rfl,rfl⟩

theorem restore_sound (ok : restore slots ts = .ok xs) : Restored slots ts xs := by
  induction ts generalizing slots xs with
  | nil =>
    cases slots with
    | nil => cases ok; exact .plain []
    | cons => cases ok
  | cons t ts ih =>
    cases slots with
    | nil => rw [restore_plain] at ok; cases ok; exact .plain _
    | cons s ss =>
      rw [restore] at ok
      by_cases prior : t.pos < s.pos
      · rw [ite_eq_left prior] at ok
        obtain ⟨_,eq,rfl⟩ := emitted ok
        exact .keep prior (ih eq)
      · rw [ite_eq_right prior] at ok
        by_cases aligned : t.pos = s.pos+1
        · rw [ite_eq_left aligned] at ok
          cases kind : t.kind with
          | decimal n =>
            cases n with
            | zero =>
              rw [kind] at ok
              obtain ⟨_,eq,rfl⟩ := emitted ok
              exact .emit aligned kind (ih eq)
            | succ => rw [kind] at ok; cases ok
          | _ => rw [kind] at ok; cases ok
        · rw [ite_eq_right aligned] at ok
          cases ok

theorem lexAll_plain {s : String} (clear : prepare s = .ok (s,[]))
    (original : Values.Source.lexAll s = .ok ts) : lexAll s = .ok (ts.map fromToken) := by
  rw [lexAll,clear]
  change (Values.Source.lexAll s >>= fun input => restore [] input) = _
  rw [original]
  exact restore_plain ts

theorem lexAll_sound {s : String} (ok : lexAll s = .ok xs) :
    ∃ masked slots ts, prepare s = .ok (masked,slots) ∧
      Values.Source.lexAll masked = .ok ts ∧ Restored slots ts xs := by
  rw [lexAll] at ok
  cases prep : prepare s with
  | error => rw [prep] at ok; cases ok
  | ok pair =>
    obtain ⟨masked,slots⟩ := pair
    rw [prep] at ok
    change (Values.Source.lexAll masked >>= fun input => restore slots input) = _ at ok
    cases raw : Values.Source.lexAll masked with
    | error => rw [raw] at ok; cases ok
    | ok ts =>
      rw [raw] at ok
      exact ⟨masked,slots,ts,rfl,raw,restore_sound ok⟩

end JsProof.Test262.Lex

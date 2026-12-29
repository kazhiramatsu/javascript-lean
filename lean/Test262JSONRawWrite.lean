import Test262JSONRawWriteRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawWrite

theorem splitRows (n : Nat) (rows : Program)
    (left : check (rows.take n) = true)
    (right : check (rows.drop n) = true) : check rows = true := by
  induction n generalizing rows with
  | zero => exact right
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      rw [List.take_succ_cons,check,List.all_cons,Bool.and_eq_true] at left
      rw [check,List.all_cons,Bool.and_eq_true]
      exact ⟨left.1,ih rs left.2 right⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.JSONRawWrite

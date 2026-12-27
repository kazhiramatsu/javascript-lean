import Test262AssignmentEnvCounterResolve

/-!
Extract the exact first Test262Error literal from the same token stream.
Compute the failing strict equality and the text produced by string addition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnvCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open AssignmentEnv
open ObjectBox (World State)
open Objects.Compound.Env (Record Resolves)
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take)
open ProxyOrigin.Read (stringKey)

def literal (ts : Tokens) : Option Text := do
  let rest ← take [.word "new",.word "Test262Error",.lp] ts
  let (.string s,tail) ← stringKey rest | none
  let _ ← take [.plus,.lp] tail
  let 35 :: 49 :: 58 :: _ := s | none
  return s

def first : Tokens → Option Text
  | [] => none
  | token::tail =>
    if token.lexeme = .word "throw" then literal tail else first tail

inductive First (s : Text) : Tokens → Prop where
  | here : literal tail = some s → First s (⟨.word "throw",line⟩::tail)
  | later : token.lexeme ≠ .word "throw" → First s tail → First s (token::tail)

theorem first_iff {s : Text} {ts : Tokens} : first ts = some s ↔ First s ts := by
  constructor
  · intro hit
    induction ts with
    | nil => cases hit
    | cons token ts ih =>
      rw [first] at hit
      split at hit
      · rename_i eq
        cases token with
        | mk lexeme line =>
          change lexeme = .word "throw" at eq
          cases eq
          exact .here hit
      · exact .later (by assumption) (ih hit)
  · intro located
    induction located with
    | here ok => rw [first,ite_eq_left rfl];exact ok
    | later ne _ ih => rw [first,ite_eq_right ne];exact ih

def predict (ts : Tokens) (p : AssignmentEnv.Program) : Option (V × V) := do
  let h ← again p.plan
  let actual ← p.plan.returned h
  guard (!ObjectBox.strict actual p.inside)
  let lead ← first ts
  let diagnostic ← ObjectBox.plus (.primitive (.text lead)) actual
  return (actual,diagnostic)

def FirstFailure (ts : Tokens) (p : AssignmentEnv.Program) (actual diagnostic : V) (h : World) : Prop :=
  Redirected p.plan h ∧ p.plan.returned h = some actual ∧
  ObjectBox.strict actual p.inside = false ∧
  ∃ lead, First lead ts ∧ ObjectBox.plus (.primitive (.text lead)) actual = some diagnostic

variable {ts : Tokens} {p : AssignmentEnv.Program} {actual diagnostic : V}

theorem predict_iff : predict ts p = some (actual,diagnostic) ↔
    ∃ h, FirstFailure ts p actual diagnostic h := by
  unfold predict
  constructor
  · intro ok
    obtain ⟨h,run,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,failed,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,msg,done⟩ := unpack ok
    cases done
    have ne : ObjectBox.strict actual p.inside = false := by
      have no := guarded failed
      cases hit : ObjectBox.strict actual p.inside with
      | false => rfl
      | true => rw [hit] at no;cases no
    exact ⟨h,again_iff.mp run,read,ne,_,first_iff.mp found,msg⟩
  · rintro ⟨_,run,read,failed,_,found,msg⟩
    refine repack (again_iff.mpr run) (repack read ?_)
    rw [failed]
    exact repack (x := ()) rfl (repack (first_iff.mpr found) (repack msg rfl))

theorem differs {h u : World} (normal : Passed p h)
    (bad : FirstFailure ts p actual diagnostic u) : h ≠ u := by
  intro eq
  cases eq
  obtain ⟨_,_,_,_,read,same,_⟩ := normal
  obtain ⟨_,seen,failed,_⟩ := bad
  cases Option.some.inj (read.symm.trans seen)
  cases same.symm.trans failed
end JsProof.Test262.AssignmentEnvCounter

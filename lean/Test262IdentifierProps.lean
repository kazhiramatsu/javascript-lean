import Test262IdentifierPropsLoop
import Test262IdentifierPropsParse

/-!
Source-to-observation bridge. Both script modes are admitted since the
object receiver is unchanged and no statement declares a reserved word.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)

def has (x : Text) : List Text → Bool
  | [] => false
  | y::ys => if x = y then true else has x ys

theorem has_iff : has x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | cons y ys ih =>
    rw [has]
    by_cases eq : x = y
    · rw [eq,ite_eq_left rfl]
      exact ⟨(fun _ => .head _),fun _ => rfl⟩
    · rw [ite_eq_right eq,ih]
      constructor
      · exact fun h => .tail _ h
      · intro h
        cases h with
        | head => exact (eq rfl).elim
        | tail _ h => exact h

def unique : List Text → Bool
  | [] => true
  | x::xs => !has x xs && decide (ownName ≠ .string x) && unique xs

theorem distinct {xs : List Text} (ok : unique xs = true) : Distinct xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [unique,Bool.and_eq_true,Bool.and_eq_true] at ok
    refine ⟨?_,of_decide_eq_true ok.1.2,ih ok.2⟩
    intro h
    have no := ok.1.1
    rw [has_iff.mpr h] at no
    cases no

def covered (fields : List Text) : List Text → Bool
  | [] => true
  | x::xs => has x fields && covered fields xs

theorem subset {fields xs : List Text} (ok : covered fields xs = true) :
    AllSeen xs fields := by
  induction xs with
  | nil => intro x h;cases h
  | cons y ys ih =>
    rw [covered,Bool.and_eq_true] at ok
    intro x h
    cases h with
    | head => exact has_iff.mp ok.1
    | tail _ mem => exact ih ok.2 _ mem

def approved (p : Program) :=
  !p.array.isEmpty && decide (p.array.length ≤ 4294967295) &&
    unique p.names && covered p.names p.array

def Observed (p : Program) :=
  approved p = true ∧ Complete p.form p.names p.array

theorem evaluated (ok : approved p = true) : Observed p := by
  refine ⟨ok,?_⟩
  rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact executed _ (distinct ok.1.2) (subset ok.2)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.IdentifierProps

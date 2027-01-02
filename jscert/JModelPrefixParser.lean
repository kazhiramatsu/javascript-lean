import Test262NumericPrefix
import Test262GeneratorMetaSyntax

/-!
The first parsed method selects the entire script. Prove that both
operands of every assertion respect that choice. Only parseInt accepts
a radix in the source grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberPrefix
open Test262 Test262.NumericPrefix
open Values (Number Text Datum)

variable {k : NumericPrefix.Op} {d : Datum} {ts more : Tokens} {c : NumericPrefix.Call}
  {e : Expected} {q : Probe}

def Calls (k : NumericPrefix.Op) (c : NumericPrefix.Call) :=
  c.op = k ∧ (c.radix ≠ none → k = .integer)

def Aligned (k : NumericPrefix.Op) : Expected → Prop
  | .number _ => True
  | .call c => Calls k c

def Row (k : NumericPrefix.Op) (q : Probe) := Calls k q.actual ∧ Aligned k q.expected

theorem input (ok : Read.afterInput k d ts = some (c,more)) : Calls k c := by
  rcases ts with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l with
  | rp =>
    cases ok
    exact ⟨rfl,fun bad => False.elim (bad rfl)⟩
  | comma =>
    cases k with
    | floating => cases ok
    | integer =>
      rw [Read.afterInput] at ok
      obtain ⟨_,_,tail⟩ := GeneratorMeta.unpack ok
      obtain ⟨⟨n,t⟩,_,done⟩ := GeneratorMeta.unpack tail
      rcases t with _ | ⟨(tok|_|_),_⟩ <;> try cases done
      cases tok <;> cases done
      exact ⟨rfl,fun _ => rfl⟩
  | _ => cases ok

theorem invoke (ok : Read.invoke k ts = some (c,more)) : Calls k c := by
  rcases ts with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l with
  | word name =>
    rcases rest with _ | ⟨(tok|_|_),_⟩ <;> try cases ok
    cases tok with
    | lp =>
      rw [Read.invoke] at ok
      obtain ⟨_,_,tail⟩ := GeneratorMeta.unpack ok
      obtain ⟨⟨_,_⟩,_,done⟩ := GeneratorMeta.unpack tail
      exact input done
    | _ => cases ok
  | _ => cases ok

theorem expected (ok : Read.expected k ts = some (e,more)) : Aligned k e := by
  unfold Read.expected at ok
  cases h : Read.numeric ts with
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [h] at ok
    cases ok
    trivial
  | none =>
    rw [h] at ok
    obtain ⟨⟨_,_⟩,read,done⟩ := GeneratorMeta.unpack ok
    cases done
    exact invoke read

theorem row (ok : Read.row k ts = some (q,more)) : Row k q := by
  rcases ts with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l <;> try cases ok
  rename_i name
  by_cases eq : name = "assert"
  case neg =>
    rw [Read.row] at ok
    · cases ok
    · intro _ bad
      cases bad
      exact eq rfl
  cases eq
  rcases rest with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l <;> try cases ok
  rcases rest with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l <;> try cases ok
  rename_i name
  by_cases eq : name = "sameValue"
  case neg =>
    rw [Read.row] at ok
    · cases ok
    · intro _ bad
      cases bad
      exact eq rfl
  cases eq
  rcases rest with _ | ⟨(l|_|_),rest⟩ <;> try cases ok
  cases l with
  | lp =>
    rw [Read.row] at ok
    obtain ⟨⟨left,t⟩,read,tail⟩ := GeneratorMeta.unpack ok
    rcases t with _ | ⟨(l|_|_),_⟩ <;> try cases tail
    cases l with
    | comma =>
      obtain ⟨⟨_,_⟩,other,tail⟩ := GeneratorMeta.unpack tail
      obtain ⟨_,_,done⟩ := GeneratorMeta.unpack tail
      cases done
      exact ⟨invoke read,expected other⟩
    | _ => cases tail
  | _ => cases ok

theorem rows {qs : List Probe} {n : Nat}
    (ok : Read.rows k n ts = some qs) : ∀ x ∈ qs, Row k x := by
  induction n generalizing ts qs with
  | zero =>
    cases ts <;> cases ok
    intro x bad
    cases bad
  | succ n ih =>
    cases ts with
    | nil =>
      cases ok
      intro x bad
      cases bad
    | cons item ts =>
      change (do
        let (first,t) ← Read.row k (item::ts)
        return first :: (← Read.rows k n t)) = some qs at ok
      obtain ⟨⟨first,t⟩,one,tail⟩ := GeneratorMeta.unpack ok
      obtain ⟨rest,other,done⟩ := GeneratorMeta.unpack tail
      cases done
      intro x mem
      cases mem with
      | head => exact row one
      | tail _ m => exact ih other _ m

theorem parsed {p : NumericPrefix.Program} (ok : parse ts = some p) :
    ∀ x ∈ p.probes, Row p.op x := by
  rcases ts with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨(l|_|_),tail⟩⟩⟩⟩⟩ <;> try cases ok
  cases l with
  | word name =>
    rw [parse] at ok
    obtain ⟨_,_,tail⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,all,done⟩ := GeneratorMeta.unpack tail
    cases done
    exact rows all
  | _ => cases ok

end JsProof.JSCert.Registered.NumberPrefix

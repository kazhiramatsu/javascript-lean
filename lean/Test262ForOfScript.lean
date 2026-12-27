import Test262ForOfBound
import Test262CompletionsDriver

/-!
Script bridge for synchronous for-of clients. A source certificate
includes the full token stream, the complete program, its final state
and the outcome of every observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
def lexAll := AsyncFromSync.lexAll

/-- Each client accepts closed syntax whose semantics is the same in
both strict and ordinary Script modes. All effects precede the verdict. -/
structure Profile (α β : Type) where
  read : Tokens → Option α
  eval : α → Option β
  accept : α → β → Bool

variable {α β : Type}

def Profile.check (d : Profile α β) (p : α) : Bool :=
  match d.eval p with
  | some result => d.accept p result
  | none => false

def Pass (d : Profile α β) (strict : Bool) (source : String) : Prop :=
  ∃ ts p result, LexedWith lexAll strict source ts ∧ d.read ts = some p ∧
    d.eval p = some result ∧ d.accept p result = true

variable {d : Profile α β} {p : α} {strict : Bool} {source : String}

theorem verdict : d.check p = true ↔
    ∃ r, d.eval p = some r ∧ d.accept p r = true := by
  rw [Profile.check]
  cases h : d.eval p with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some r =>
    constructor
    · exact fun valid => ⟨r,rfl,valid⟩
    · rintro ⟨_,eq,valid⟩; cases eq; exact valid

theorem pass_both {raw header body : String} {ts : Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : d.read ts = some p)
    (ok : d.check p = true) (strict : Bool) : Pass d strict (script strict raw) := by
  obtain ⟨r,evaluated,result⟩ := verdict.mp ok
  exact ⟨ts,p,r,lexedWith lexAll bind comment tokens strict,read,evaluated,result⟩

theorem Pass.replay (ok : Pass d strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ d.read ts = some p ∧ d.check p = true := by
  obtain ⟨ts,p,r,lexed,read,observed,accepted⟩ := ok
  exact ⟨ts,p,lexed,read,verdict.mpr ⟨r,observed,accepted⟩⟩

def sameNat (n k : Nat) : Bool :=
  Harness.same (Completions.Scalar.num n).datum (Completions.Scalar.num k).datum

theorem numeric {n k} (ok : sameNat n k = true) :
    (Completions.Scalar.num n).datum = (Completions.Scalar.num k).datum :=
  (Harness.same_iff _ _).mp ok

end JsProof.Test262.ForOf

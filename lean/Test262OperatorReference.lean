import Test262OperatorReferenceReadOrder
import Test262OperatorReferenceSymbol

/-!
Two closed clients. Symbol identity is quantified over all earlier registries. The null then undefined client handles arbitrary key objects and hook implementations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorReference
def approved : Program → Bool
  | .symbol b => decide (run b (.symbol 0) = .passed)
  | .reads a b =>
    match a.base,b.base with
    | .null,.undef => true
    | _,_ => false

def Runs : Program → Prop
  | .symbol b => Conforms b
  | .reads a b => a.base = .null ∧ b.base = .undef ∧ Access a ∧ Access b

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | symbol b => rw [approved,decide_eq_true_eq,Runs,conforms_iff]
  | reads a b =>
    obtain ⟨x,s⟩ := a
    obtain ⟨y,t⟩ := b
    cases x <;> cases y
    · constructor
      · intro k; cases k
      · intro k; cases k.2.1
    · exact ⟨fun _ => ⟨rfl,rfl,catches _,catches _⟩,fun _ => rfl⟩
    · constructor
      · intro k; cases k
      · intro k; cases k.1
    · constructor
      · intro k; cases k
      · intro k; cases k.1

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.OperatorReference

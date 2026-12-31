import Test262SmTypedFindRead

/-!
Replay the complete Script and recover every proved query, including the accumulated constructor and receiver checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFind
open JsProof.Test262.Runtime (Tokens)

def capacity (p : Program) := decide (p.arity = 1 ∧ p.special.length ≤ 10 ∧ p.trials.length = 6)
def firstInput (p : Program) := SmTypedWalk.checkInput p.input
def floatsAt (p : Program) (e : Objects.TypedArrays.Element) := SmTypedData.acceptsKind e p.special
def outcomes (p : Program) := p.trials.all (Trial.check p.last p.special SmTypedMethods.plain)

theorem assembled {p : Program} (bounds : capacity p = true) (data : firstInput p = true)
    (left : checkPair p false = true) (right : checkPair p true = true)
    (a : floatsAt p .float32 = true) (b : floatsAt p .float64 = true)
    (c : floatsAt p .float16 = true) (success : outcomes p = true) :
    approved p = true := by
  obtain ⟨n,sizes⟩ := of_decide_eq_true bounds
  rw [approved,Bool.and_eq_true,checkShell,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    checkSpecial,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨⟨decide_eq_true n,data⟩,left⟩,right⟩,⟨decide_eq_true sizes,?_⟩,success⟩
  rw [SmTypedData.floats,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true,
    List.all_cons,Bool.and_eq_true]
  exact ⟨a,b,c,rfl⟩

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

end JsProof.Test262.SmTypedFind

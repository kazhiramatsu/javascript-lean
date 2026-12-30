import Test262GroupedRefRead

/-!
The bare deletion Script receives a sloppy certificate only. The mixed typeof and property deletion Script must pass independently in both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GroupedRef
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)
open ObjectBox (World)
open AssignmentVariable (initial scope ctx)

def both (p : Program) := approved false p && approved true p
def onlySloppy (p : Program) := approved false p && !approved true p

def Pass (strict : Bool) (source : String) :=
  ∃ ts p w, LexedWith lex strict source ts ∧ parse ts = some p ∧ Passed strict p w

variable {raw header body : String} {ts : Runtime.Tokens} {p : Program}

theorem proof (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokenized : lex body = .ok ts) (parsed : parse ts = some p)
    {strict} (ok : approved strict p = true) : Pass strict (script strict raw) := by
  obtain ⟨w,yes⟩ := approved_iff.mp ok
  exact ⟨ts,p,w,lexedWith lex bind comment tokenized strict,parsed,yes⟩

theorem verified (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokenized : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : both p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨loose,tight⟩ := Bool.and_eq_true _ _ |>.mp ok
  cases strict
  · exact proof bind comment tokenized parsed loose
  · exact proof bind comment tokenized parsed tight

theorem verifiedSloppy (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokenized : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : onlySloppy p = true) : Pass false (script false raw) :=
  proof bind comment tokenized parsed (Bool.and_eq_true _ _ |>.mp ok).1

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,w,b,c,d⟩ := ok
  exact ⟨ts,p,b,c,approved_iff.mpr ⟨w,d⟩⟩

end JsProof.Test262.GroupedRef

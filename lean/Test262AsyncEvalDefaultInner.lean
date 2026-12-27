import Test262AsyncEvalParamsScope

/-!
Eval code is a decoded UTF-16 string. A single var statement may omit its final semicolon. Only the end-of-input ASI case is added to the shared statement decoder. Syntax that fails to parse cannot witness the expected exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open Values (Text)
abbrev Tokens := Runtime.Tokens
abbrev Declaration := ScopeEval.Inner.Declaration

def terminator : Tokens → Bool
  | [] => false
  | [⟨.semi,_⟩] => true
  | _ :: ts => terminator ts

def terminate (ts : Tokens) : Tokens :=
  if terminator ts then ts else ts ++ [⟨.semi,false⟩]

/-- The counter is a free reference in the fixed function body. The
program cannot declare it in a parameter expression. -/
def admissible (name : String) : Bool :=
  Realm.scriptIdentifier name && decide (name ≠ "callCount" ∧ name ≠ "arguments")

def inner (units : Text) : Option Declaration := do
  guard (units.all (fun n => n < 128))
  guard ((ScopeEval.Inner.code units).map Char.toNat = units)
  let ts ← Runtime.Lex.scan false (units.length+1) false (ScopeEval.Inner.code units)
  let d ← ScopeEval.Inner.decode (terminate ts)
  guard (admissible d.name)
  return d

def Parsed (units : Text) (d : Declaration) : Prop :=
  units.all (fun n => n < 128) = true ∧ (ScopeEval.Inner.code units).map Char.toNat = units ∧
  (∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code units) ts ∧
    ScopeEval.Inner.Statement (terminate ts) d) ∧ admissible d.name = true

theorem parsed {units : Text} {d : Declaration} (h : inner units = some d) :
    Parsed units d := by
  unfold inner at h
  obtain ⟨_,ascii,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,same,h⟩ := AsyncEdge.bind_some h
  obtain ⟨ts,scan,h⟩ := AsyncEdge.bind_some h
  obtain ⟨decl,decoded,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,legal,e⟩ := AsyncEdge.bind_some h
  cases e
  exact ⟨AsyncEdge.guard_true ascii,AsyncEdge.guard_true same,
    ⟨ts,Runtime.Lex.scan_sound scan,ScopeEval.Inner.decoded decoded⟩,AsyncEdge.guard_true legal⟩

theorem Parsed.distinct {text : Text} {d : Declaration} (h : Parsed text d) :
    d.name ≠ "callCount" ∧ d.name ≠ "arguments" := by
  have legal := h.2.2.2
  rw [admissible,Bool.and_eq_true] at legal
  exact of_decide_eq_true legal.2

end JsProof.Test262.AsyncEvalDefault

import Test262RegExpSetFoldTerms

/-! Parse one set, optionally wrapped in paired assertions.
Require the v flag. Complements are checked for unit width. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetFold
open Values (Text)
open Objects.RegExpSetFold (Rule Atom)
abbrev SetExpr := Objects.RegExpSetFold.Expr

def mode : Text → Option Bool
  | [118] => some false
  | [105,118] | [118,105] => some true
  | _ => none

def classEnd (e : SetExpr) : Text → Option (SetExpr × Text)
  | 93 :: t => some (e,t)
  | _ => none

def combine (a : Atom) : Text → Option (SetExpr × Text)
  | 93 :: t => some (.one a,t)
  | 38 :: 38 :: ts => do
    let (b,t) ← operand ts
    classEnd (.both a b) t
  | 45 :: 45 :: ts => do
    let (b,t) ← operand ts
    classEnd (.remove a b) t
  | ts => do
    let (b,t) ← operand ts
    classEnd (.either a b) t

def bracket (inv : Bool) (ts : Text) := do
  let (a,t) ← operand ts
  let (e,u) ← combine a t
  return (e,inv,u)

def body : Text → Option (SetExpr × Bool × Text)
  | 91 :: 94 :: ts => bracket true ts
  | 91 :: ts => bracket false ts
  | ts => do
    let (a,t) ← property ts
    return (.one a,false,t)

def anchors : Text → Bool × Text
  | 94 :: ts => (true,ts)
  | ts => (false,ts)

def tailOf (anch : Bool) : Text := if anch then [36] else []

def compile (s f : Text) : Option Rule := do
  let b ← mode f
  let (anch,start) := anchors s
  let (e,inv,t) ← body start
  let p : Rule := ⟨e,inv,anch,b⟩
  if t = tailOf anch ∧ p.valid = true then return p else none

theorem decoded (ok : compile s f = some p) :
    mode f = some p.fold ∧ p.anchored = (anchors s).1 ∧
    body (anchors s).2 = some (p.expr,p.inverted,if p.anchored then [36] else []) ∧
    p.expr.uniform = true ∧ 0 < p.expr.width ∧
    (p.inverted = true → p.expr.width = 1) := by
  unfold compile at ok
  obtain ⟨b,flags,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases h : anchors s with
  | mk anchor start =>
    rw [h] at rest
    obtain ⟨⟨e,inv,t⟩,parsed,done⟩ := Objects.Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next facts =>
      cases done
      rw [facts.1] at parsed
      obtain ⟨uniform,valid⟩ := Bool.and_eq_true_iff.mp facts.2
      exact ⟨flags,rfl,parsed,uniform,of_decide_eq_true valid⟩
    next => cases done

end JsProof.Test262.RegExpSetFold

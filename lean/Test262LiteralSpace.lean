import Test262LiteralSpaceProbe

/-!
The same token and intrinsic object semantics apply to every admissible separator. The proof of a supplied Script still consumes its own complete source and records the exact gap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩




theorem same_literal {a b : Tokens} (same : a.literal = b.literal) : parse a = parse b := by
  unfold parse
  rw [same]

theorem example_accepted : check sample = true := by decide +kernel

theorem every_separator {n} (member : NumericText.space n = true) :
    Scanned (exampleInput n) (exampleTokens n) ∧ parse (exampleTokens n) = some sample ∧
      Effects sample := ⟨separates member,rfl,(check_iff _).mp example_accepted⟩

theorem Pass.behavior {caller src} (ok : Pass caller src) :
    ∃ header body ts p i t, src = script caller (header ++ body) ∧ headerOK header = true ∧
      Scanned (bytes body) ts ∧ ts.between.isEmpty = false ∧
      (∀ n ∈ ts.between, n ∈ canonical) ∧
      RegExpModifier.spelling ts.literal = some p.literal ∧
      Returns RegExpModifier.initial p i t ∧
      LiteralSpace.body caller p RegExpModifier.initial = some (.normal (some (.object i)),t) := by
  obtain ⟨ts,p,⟨a,b,source,header,lexed⟩,parsed,⟨i,t,result⟩⟩ := ok
  have scanned := lex_iff.mp lexed
  obtain ⟨_,_,_,_,_,middle,_⟩ := scanned.parts
  exact ⟨a,b,ts,p,i,t,source,header,scanned,scanned.separated,middle.named.1,
    (parse_iff.mp parsed).1,result,result.evaluation caller⟩

/-- The independent readback probe begins after the Script completes.
This stronger entry point binds the exact tested literal to the source. -/
def Selected (caller : Bool) (src : String) :=
  Pass caller src ∧ ∃ ts i r,
    LexedWith lex caller src ts ∧ parse ts = some sample ∧
    Returns RegExpModifier.initial sample i r ∧
    ∃ q h, make sample RegExpModifier.initial = some (q,i,r) ∧
      RegExpModifier.Tested r.scope q i r.heap queries h ∧ lastIndex h i = some advanced

theorem selected {raw header body : String} {ts}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some sample)
    (strict : Bool) : Selected strict (script strict raw) := by
  obtain ⟨i,r,ret⟩ := (check_iff sample).mp example_accepted
  exact ⟨pass_both bind comment tokens parsed example_accepted strict,
    ts,i,r,lexedWith lex bind comment tokens strict,parsed,ret,inspect ret⟩

end JsProof.Test262.LiteralSpace

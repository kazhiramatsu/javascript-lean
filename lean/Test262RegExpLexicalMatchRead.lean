import Test262RegExpLexicalMatchTerms

/-! Require at least one RegExp call and one observation. Declarations
are uniformly lexical, all let or all const. Every binding is fresh
and names reserved by the global realm are unavailable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpLexicalMatch
open RegExpNameScan (Tokens)
abbrev lexAll := RegExpSetScan.lexAll

def rows (keyword : String) : Nat → List String → Tokens → Option (List Statement)
  | _,_,[] => some []
  | 0,_,_ => none
  | k+1,bound,.word kw :: .word n :: .gt :: ts => do
    guard (kw = keyword)
    guard (Realm.scriptIdentifier n && !bound.contains n)
    let (v,.semi :: tail) ← initValue bound ts | none
    return .bind n v :: (← rows keyword k (n :: bound) tail)
  | k+1,bound,ts => do
    let (o,tail) ← assertion bound ts
    return .compare o :: (← rows keyword k bound tail)

def called : Statement → Bool
  | .bind _ (.exec ..) => true
  | _ => false

def observed : Statement → Bool
  | .compare _ => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  let .word kind :: _ := ts | none
  guard (kind = "let" ∨ kind = "const")
  let program ← rows kind ts.length [] ts
  guard (program.any called && program.any observed)
  return ⟨decide (kind = "const"),program⟩

theorem parsed (ok : parse ts = some c) :
    c.rows.any called = true ∧ c.rows.any observed = true := by
  unfold parse at ok
  split at ok
  · obtain ⟨_,_,more⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,_,more⟩ := Objects.Assign.bind_some_iff.mp more
    unfold guard at more
    split at more
    next pair =>
      obtain ⟨_,_,done⟩ := Objects.Assign.bind_some_iff.mp more
      cases done
      exact Bool.and_eq_true_iff.mp pair
    next => cases more
  · cases ok

end JsProof.Test262.RegExpLexicalMatch

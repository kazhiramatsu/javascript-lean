import Test262SwitchScopeReadBlock

/-!
The ordinary profile excludes all direct eval operations. The noStrict profile requires a real eval in the first discriminant. The bare-var profile contains exactly a single switch, with all its repeated declarations hoisted before selection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken)
open ParameterScope.Read (literal)

def assertion (h : Header) (ts : Tokens) : Option (Assertion × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (who,ts) ← if let some tail := take [.word "x"] ts then pure (none,tail)
    else do
      let (n,tail) ← name ts
      guard (h.names.contains n)
      pure (some n,← take [.lp,.rp] tail)
  let (expected,ts) ← literal (← take [.comma] ts)
  let ts ← if let some tail := take [.comma] ts then do
      let (_,tail) ← textToken tail
      pure tail
    else pure ts
  pure (⟨who,expected⟩,← take [.rp,.semi] ts)

def observations (h : Header) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    if let some (b,tail) := block h ts then
      pure (.enter b::(← observations h k tail))
    else
      let (p,tail) ← assertion h ts
      pure (.compare p::(← observations h k tail))

def read (dynamic : Bool) (ts : Tokens) : Option Program := do
  let (h,ts) ← header dynamic ts
  let (b,ts) ← block h ts
  match h.mode with
  | .bare =>
    guard ts.isEmpty
    pure ⟨h.mode,h.names,[.enter b]⟩
  | _ =>
    let rest ← observations h 14 ts
    guard (!rest.isEmpty)
    pure ⟨h.mode,h.names,.enter b::rest⟩

def enabled : List Action → Bool
  | .enter ⟨false,.save (some _) _ _,_⟩::_ => true
  | _ => false

def parseWith (dynamic : Bool) (ts : Tokens) : Option Program := do
  let p ← read dynamic ts
  guard (decide (p.mode.evalEnabled = dynamic))
  guard (decide (enabled p.actions = dynamic))
  pure p

def parse := parseWith false

theorem profile {mode ts p} (ok : parseWith mode ts = some p) :
    p.mode.evalEnabled = mode ∧ enabled p.actions = mode := by
  obtain ⟨a,_,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,first,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,second,eq⟩ := GeneratorMeta.unpack ok
  cases eq
  exact ⟨of_decide_eq_true (GeneratorMeta.guarded first),
    of_decide_eq_true (GeneratorMeta.guarded second)⟩

end JsProof.Test262.SwitchScope

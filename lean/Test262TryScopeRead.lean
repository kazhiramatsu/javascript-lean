import Test262TryScopeReadCells

/-!
Parse all throw operands, catch binding forms, saves, assignments and SameValue calls. The ordinary profile excludes every eval expression. The separate non-strict parser requires one direct call with an explicitly parsed inner declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken)
open ParameterScope.Read (literal)

def defaultCapture (ts : Tokens) :=
  (take [.word "probeParam",.eq] ts).bind closure

def parameter : Reader Pattern := fun ts => do
  if let some tail := take [.word "x",.rp] ts then pure (.simple,tail)
  else if let some tail := take [.word "_",.rp] ts then pure (.other,tail)
  else
    let ts ← take [.lb] ts
    let first := take [.word "x",.comma] ts
    let ts ← take [.word "_",.eq] (first.getD ts)
    let (source,ts) ← if let some tail := take [.lp,.word "eval",.lp] ts then do
        guard first.isNone
        let (code,tail) ← textToken tail
        let tail ← defaultCapture (← take [.rp,.comma] tail)
        pure (some code,← take [.rp] tail)
      else do
        pure (none,← defaultCapture ts)
    pure (.defaults first.isSome source,← take [.rb,.rp] ts)

def probe : Reader Probe := fun ts => do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (key,ts) ← if let some tail := take [.word "x"] ts then pure (Origin.outer,tail)
    else do
      let (name,tail) ← probeName ts
      pure (Origin.call name,← take [.lp,.rp] tail)
  let (x,ts) ← literal (← take [.comma] ts)
  let ts ← if let some us := take [.comma] ts then do
      let (_,us) ← textToken us
      pure us
    else pure ts
  pure (⟨key,x⟩,← take [.rp,.semi] ts)

def moreProbes : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,ts) ← probe ts
    pure (q :: (← moreProbes n ts))

def parseWith (dynamic : Bool) (ts : Tokens) : Option Program := do
  let (h,ts) ← headers 9 {} ts
  let some lexX := h.lexical | none
  let (a,ts) ← instructions .attempt 9 {} (← take [.word "try",.lc] ts)
  let (x,ts) ← payload ts
  let ts ← take [.semi,.rc,.word "catch",.lp] ts
  let (p,ts) ← parameter ts
  guard (p.code.isSome = dynamic)
  let (b,ts) ← instructions .handler 9 {} (← take [.lc] ts)
  guard (!(p.hasX && (b.lexical || b.redeclared)))
  guard (!(lexX && (a.redeclared || b.redeclared || dynamic)))
  let (c,ts) ← instructions .outside 9 {} (← take [.rc] ts)
  let (first,ts) ← probe ts
  pure ⟨h.destinations,lexX,h.before,a.instructions,x,p,b.lexical,b.instructions,
        c.instructions,first,← moreProbes 11 ts⟩

def parse := parseWith false

theorem profile {mode ts p} (ok : parseWith mode ts = some p) :
    p.pattern.code.isSome = mode := by
  unfold parseWith at ok
  obtain ⟨⟨h,tail⟩,_,ok⟩ := GeneratorMeta.unpack ok
  dsimp only at ok
  cases e : h.lexical with
  | none => rw [e] at ok;cases ok
  | some lexical =>
    rw [e] at ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨pat,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,accepted,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨b,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ScopeEval.allowed accepted

theorem no_eval {ts p} (ok : parse ts = some p) : p.pattern.code = none := by
  have allowed := profile ok
  cases eq : p.pattern.code with
  | none => rfl
  | some v => rw [eq] at allowed;cases allowed

end JsProof.Test262.TryScope

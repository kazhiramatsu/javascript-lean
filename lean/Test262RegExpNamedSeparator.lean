import Test262RegExpNamedSeparatorRead

/-! Complete Script check for named capture splitting. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedSeparator
open WorldReplay (Delta checkpoint)

def proposal (p : Program) : Option Delta := do
  let h ← run initial (p.take 1)
  return ⟨h.nodes.drop initial.nodes.length⟩

theorem staged {p : Program} {d : Delta} (ne : p.isEmpty = false)
    (first : run initial (p.take 1) = some (checkpoint initial [d] 1))
    (tail : (run (checkpoint initial [d] 1) (p.drop 1)).isSome = true) : check p = true := by
  unfold run at first
  have cut := WorldReplay.continue_after step initial (p.take 1) (p.drop 1)
  rw [List.take_append_drop,first] at cut
  rw [check,ne,run,cut]
  exact tail

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpUnicodeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.RegExpNamedSeparator

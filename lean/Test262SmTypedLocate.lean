import Test262SmTypedLocateRead

/-!
The complete Script has two direction-specific blocks. Both are mandatory, with no trailing tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLocate
open JsProof.Test262.Runtime (Tokens)

def build (head : Head) (arms two : List Item) (endPart : End) (n : Narrow) : Block :=
  ⟨head.length,head.basic ++ arms ++ two ++ endPart.tests ++ n.cases,endPart.text,n.wide⟩

def block (last : Bool) (ts : Tokens) : Option (Block × Tokens) := do
  let (a,t) ← basic last ts
  let (b,t) ← split last t
  let (c,t) ← group last .direct 6 t
  let (d,t) ← hostile last t
  let (e,t) ← narrow last t
  pure (build a b c d e,t)

def parse (ts : Tokens) : Option Program := do
  let (front,t) ← block false ts
  let (back,[]) ← block true t | none
  pure ⟨front,back⟩

theorem parsed_block {last ts v w x y z a b c d e}
    (first : basic last ts = some (a,v)) (second : split last v = some (b,w))
    (third : group last .direct 6 w = some (c,x)) (fourth : hostile last x = some (d,y))
    (fifth : narrow last y = some (e,z)) : block last ts = some (build a b c d e,z) :=
  GeneratorMeta.repack first (GeneratorMeta.repack second (GeneratorMeta.repack third
    (GeneratorMeta.repack fourth (GeneratorMeta.repack fifth rfl))))

theorem parsed {ts t a b} (first : block false ts = some (a,t))
    (second : block true t = some (b,[])) : parse ts = some ⟨a,b⟩ :=
  GeneratorMeta.repack first (GeneratorMeta.repack second rfl)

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

end JsProof.Test262.SmTypedLocate

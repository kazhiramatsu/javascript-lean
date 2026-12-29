import Test262Uint8LimitRead

/-!
The bound includes the entire pair of nested loops. The memory end state is related to the initial backing and every committed write to the same destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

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


theorem Pass.effects (ok : Pass strict source) (id : Nat) (le : Bool) (h : Bytes) :
    ∃ ts p k t ys, LexedWith lex strict source ts ∧ parse ts = some p ∧
      paint id 0 p.start h = some k ∧ Execution id le k p.start p.commands t ys ∧
      Frame id p.size h t ∧ Points id le t 0 ys ∧ ys.length = p.size := by
  obtain ⟨ts,p,read,parsed,run⟩ := ok
  obtain ⟨k,t,ys,actual⟩ := run.actual id le h
  exact ⟨ts,p,k,t,ys,read,parsed,actual⟩

theorem Pass.executed (ok : Pass strict source) :
    ∃ ts p ys, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.commands.isEmpty = false ∧ Chain p.start p.commands ys := by
  obtain ⟨ts,p,read,parsed,nonempty,ys,run⟩ := ok
  exact ⟨ts,p,ys,read,parsed,nonempty,run⟩

end JsProof.Test262.Uint8Limit

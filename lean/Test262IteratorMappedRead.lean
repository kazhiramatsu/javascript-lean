import Test262IteratorMappedTerms

/-! Require every push and every observation to resolve to the
corresponding declaration. Chained calls expose only the last helper
unless a binding explicitly retains the intermediate object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open BoundInvocation (Input Reader scalar)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)

def which (s : Scope) (x : String) : Option Which :=
  if s.first == some x then some .first
  else if s.second == some x then some .second
  else none

def arg : Reader (Option Values.Datum)
  | .rp :: t => some (none,t)
  | t => do
    let (v,.rp :: t) ← scalar t | none
    return (some v,t)

def observation (s : Scope) (ts : Input) : Option (Command × Input) := do
  let .word x :: .dot :: .word "next" :: .lp :: t ← IteratorEager.assertion ts | none
  let target ← which s x
  let (a,.dot :: .word k :: .comma :: t) ← arg t | none
  guard (k == "value" || k == "done")
  let (v,t) ← scalar t
  return (.next target a (k == "done") v,← PrototypeGlobals.finish t)

def command (s : Scope) : Reader Command
  | .word x :: .dot :: .word "push" :: .lp :: .number n :: .rp :: .semi :: t => do
    guard (s.array == some x)
    return (.push n,t)
  | t => observation s t

def commands (s : Scope) : Nat → Input → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command s t
    return c :: (← commands s n t)

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let ((p,s),t) ← openScript (ts.map Runtime.Token.lexeme)
  let c :: cs ← commands s 24 t | none
  return ⟨p,c::cs⟩

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorMapped

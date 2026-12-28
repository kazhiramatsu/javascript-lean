import Test262DescriptorReceiverGuard

/-! Dormant functions do not execute their bodies. Their declaration
and parameter lists are read in full. Empty bodies and an addition of
two distinct parameters are admitted. Array cells must be primitive
literals or elisions. Neither callable metadata nor indexed elements
are used by the guarded descriptor language. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorReceiver
open DescriptorScripts (Statement localName)
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorView (Term Family)
abbrev lexAll := SearchScripts.lexAll

def specialized : Reader Statement
  | .word "var" :: .word x :: .gt :: .word "function" :: .lp :: .word a ::
    .comma :: .word b :: .rp :: .lc :: .word "return" :: .word left ::
    .sign false :: .word right :: .semi :: .rc :: .semi :: ts => do
      guard (localName x && localName a && localName b &&
        a != b && left == a && right == b)
      return (.declare x (some (.instance functionSource)),ts)
  | .word "Function" :: .dot :: .word "prototype" :: .dot :: .word prop :: .gt :: ts => do
      let (value,.semi :: tail) ← DescriptorView.value 16 ts | none
      let key := DescriptorScripts.string (Assignments.ascii prop)
      return (.act (.write (.name functionTarget) key value),tail)
  | _ => none

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  let (x,tail) ← specialized ts <|> DescriptorView.statement ts
  match x with
  | .declare name (some (.array items)) =>
    guard (items.length ≤ 4294967295 && items.all (fun d => match d with
      | none => true
      | some v => v.eval.isSome))
    return (.declare name (some (.instance Family.array.owner)),tail)
  | .declare name (some (.closure .empty)) =>
    return (.declare name (some (.instance functionSource)),tail)
  | _ => return (x,tail)

def sequence : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← statement ts
    return x :: (← sequence n rest)

def parse (tokens : Lex.Tokens) : Option (List Statement) := do
  guard (DescriptorScripts.contiguous tokens)
  let p ← sequence tokens.length (tokens.map Lex.Token.kind)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧ safe p = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨boundary,valid⟩

end JsProof.Test262.DescriptorReceiver

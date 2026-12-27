import Test262CopyObservations

/-! Accept only a complete invocation with one record argument containing
a spread. Pair the parsed assertions with the explicitly selected helper
profile before evaluating the script. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Values

namespace Parser
open Assignments.Parser

private def body : Nat → Reader (List Test × Nat)
  | _, .word "callCount" :: .sign false :: .gt :: .decimal n :: .semi :: .rc :: rest =>
    some (([],n),rest)
  | n+1, xs => do
    let (item,more) ← test xs
    let ((tests,bump),tail) ← body n more
    return ((item :: tests,bump),tail)
  | 0,_ => none

private def invoke (constructor : Bool) : Reader (Form × List Entry)
  | .dot :: .word "apply" :: .lp :: .word "null" :: .comma :: .lb :: xs => do
    guard (!constructor)
    let (es,.rb :: .rp :: .rp :: .semi :: tail) ← entries xs | none
    return ((.apply,es),tail)
  | .lp :: xs => do
    let (es,rest) ← entries xs
    match constructor,rest with
    | false,.rp :: .rp :: .semi :: tail => return ((.call,es),tail)
    | true,.rp :: .semi :: tail => return ((.construct,es),tail)
    | _,_ => none
  | _ => none

def read (xs : Tokens) : Option Statement := do
  let (env,rest) ← setup xs.length xs
  let (constructor,.word "function" :: .lp :: .word "obj" :: .rp :: .lc :: more) ←
    (match rest with
    | .lp :: xs => some (false,xs)
    | .word "new" :: xs => some (true,xs)
    | _ => none) | none
  let ((tests,bump),args) ← body more.length more
  guard (!tests.isEmpty)
  let ((form,es),.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "callCount" :: .comma :: .decimal expected :: .rp :: .semi :: []) ←
    invoke constructor args | none
  guard (es.any (fun e => match e with | .spread _ => true | _ => false))
  return ⟨env,form,es,tests,bump,expected⟩

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) := do
  let s ← Parser.read (ts.map Source.Token.kind)
  return [s]

def helpers (profile : Profile) (body : List Test) : Bool :=
  let verify := body.any (fun t => match t with | .verify .. => true | _ => false)
  let compare := body.any (fun t => match t with | .compare _ => true | _ => false)
  match profile with
  | .plain => !verify && !compare
  | .properties => verify && !compare
  | .compare => !verify && compare

theorem parse_single {ts : Source.Tokens} {ss : List Statement}
    (parsed : parse ts = some ss) :
    ∃ s, ss = [s] ∧ Parser.read (ts.map Source.Token.kind) = some s := by
  unfold parse at parsed
  cases read : Parser.read (ts.map Source.Token.kind) with
  | none => rw [read] at parsed; cases parsed
  | some s => rw [read] at parsed; cases parsed; exact ⟨s,rfl,rfl⟩

theorem helpers_unique {p q : Profile} {body : List Test}
    (a : helpers p body = true) (b : helpers q body = true) : p = q := by
  unfold helpers at a b
  generalize List.any body _ = v at a b
  generalize List.any body _ = c at a b
  cases p <;> cases q <;> cases v <;> cases c <;> first | rfl | (cases a <;> cases b)

end JsProof.Test262.CopyScripts

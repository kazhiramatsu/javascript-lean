import Test262HeritageRead

/-!
The check consumes every statement after the first class. A throwing
callback contains one complete construction. An optional local declaration
in the callback can only bind a construction without arguments.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

private def errorKind : String → Option Failure
  | "ReferenceError" => some .reference
  | "TypeError" => some .typeError
  | _ => none

private def thrown (ts : Tokens) : Option (Statement × Tokens) := do
  let ⟨.word tag,_,_⟩ :: ⟨.comma,_,_⟩ :: ⟨.word "function",_,_⟩ :: params := ts | none
  let error ← errorKind tag
  let ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.lc,_,_⟩ :: body := params | none
  let binding := localBinding body
  let (ctor,arg,tail) ← make ((binding.map Prod.snd).getD body)
  if binding.isSome then guard (arg = .absent)
  let ⟨.rc,_,_⟩ :: ⟨.rp,_,_⟩ :: ⟨.semi,_,_⟩ :: rest := tail | none
  guard (classBinding ctor)
  return (.construct ⟨ctor,arg,.raises error⟩,rest)

private def relation : Tokens → Option (String × String × Tokens)
  | ⟨.word x,_,_⟩ :: ⟨.word "instanceof",_,_⟩ :: ⟨.word y,_,_⟩ :: ⟨.rp,_,_⟩ :: tail =>
    some (x,y,tail)
  | _ => none

private def assertion : Read Statement
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "throws",_,_⟩ :: ⟨.lp,_,_⟩ :: ts =>
    thrown ts
  | ⟨.word "assert",_,_⟩ :: ⟨.lp,_,_⟩ :: ⟨.bang,_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (x,y,tail) ← relation ts
    let ⟨.rp,_,_⟩ :: ⟨.semi,_,_⟩ :: rest := tail | none
    return (.instanceOf x y false,rest)
  | ⟨.word "assert",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (x,y,tail) ← relation ts
    let ⟨.semi,_,_⟩ :: rest := tail | none
    return (.instanceOf x y true,rest)
  | _ => none

private def newStatement (ts : Tokens) : Option (Statement × Tokens) := do
  let binding := localBinding ts
  let (name,arg,tail) ← make ((binding.map Prod.snd).getD ts)
  if name = "ArrayBuffer" then
    let some (localVar,_) := binding | none
    let .natural n := arg | none
    return (.buffer localVar n,tail)
  guard (classBinding name)
  return (.construct ⟨name,arg,.normal (binding.map Prod.fst)⟩,tail)

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  if let some (d,rest) := declaration ts then return (.declare d,rest)
  assertion ts <|> newStatement ts

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (x,tail) ← statement ts
    return x :: (← statements n tail)

def parse (ts : Tokens) : Option Program := do
  let (first,tail) ← declaration ts
  let base ← builtin first.parent
  let rest ← statements 32 tail
  guard (rest.any Statement.assertion)
  return ⟨first.parent,base,.declare first :: rest⟩

theorem parsed_family {ts p} (ok : parse ts = some p) :
    builtin p.parent = some p.builtin ∧ p.statements.any Statement.assertion = true := by
  unfold parse at ok
  cases head : declaration ts with
  | none => rw [head] at ok; cases ok
  | some pair =>
    obtain ⟨first,tail⟩ := pair
    rw [head] at ok
    change (do
      let base ← builtin first.parent
      let rest ← statements 32 tail
      guard (rest.any Statement.assertion)
      return Program.mk first.parent base (.declare first :: rest)) = _ at ok
    cases family : builtin first.parent with
    | none => rw [family] at ok; cases ok
    | some base =>
      rw [family] at ok
      change (do
        let rest ← statements 32 tail
        guard (rest.any Statement.assertion)
        return Program.mk first.parent base (.declare first :: rest)) = _ at ok
      cases parsed : statements 32 tail with
      | none => rw [parsed] at ok; cases ok
      | some rest =>
        rw [parsed] at ok
        change (do guard (rest.any Statement.assertion)
                   return Program.mk first.parent base (.declare first :: rest)) = some p at ok
        cases tests : rest.any Statement.assertion with
        | false => rw [tests] at ok; cases ok
        | true => rw [tests] at ok; cases ok; exact ⟨family,tests⟩

end JsProof.Test262.Heritage

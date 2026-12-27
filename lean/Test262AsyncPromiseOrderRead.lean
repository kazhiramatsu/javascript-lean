import Test262AsyncPromiseOrderReadTerm

/-!
The complete token stream selects the compareArray profile. The whitelist permits compareArray only in assert.compareArray. The evaluated listener must independently confirm that the probe ran.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Scope take)

def statement (s : Scope) : Reader (Scope × List Statement)
  | ⟨.word "var",_⟩::ts | ⟨.word "let",_⟩::ts | ⟨.word "const",_⟩::ts =>
    declarations s 9 ts
  | ts => do
    if let some (n,rest) := sequencePush ts then
      guard s.sequence
      return ((s,[.push n]),rest)
    let (x,ts) ← expression s ts
    guard (originValue x && !x.links.isEmpty)
    return ((s,[.eval none x]),← take [.semi] ts)

def statements (s : Scope) : Nat → Tokens → Option (List Statement)
  | _,[] => if s.sequence then some [] else none
  | 0,_ => none
  | n+1,ts => do
    let ((next,stmts),rest) ← statement s ts
    return stmts ++ (← statements next n rest)

def usesCompare (ts : Tokens) : Bool :=
  ts.any fun token =>
    match token.lexeme with
    | .word "compareArray" => true
    | _ => false

def parse (compare : Bool) (ts : Tokens) : Option File := do
  guard (usesCompare ts == compare)
  return ⟨← statements {} 25 ts,compare⟩

theorem parsed {c : Bool} {ts : Tokens} {f : File} (ok : parse c ts = some f) :
    usesCompare ts = c ∧ statements {} 25 ts = some f.statements ∧ f.compare = c := by
  unfold parse at ok
  obtain ⟨feature,ok⟩ := AsyncPromiseIter.guardSome ok
  obtain ⟨xs,read,ok⟩ := Async.bind_some ok
  cases ok
  exact ⟨beq_iff_eq.mp feature,read,rfl⟩

end JsProof.Test262.AsyncPromiseOrder

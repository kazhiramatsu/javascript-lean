import Test262AsyncThenableBody

/-!
Acyclic immutable data. Each object has a fresh identity. Only prior
bindings are referenced and the input array is nonempty and dense.
The operation is read from the call site, including the all call in
the fixture filed under any.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open AsyncPromiseIter (take number operation)

def declaration (s : Scope) : Reader Scope := fun ts => do
  let (kind,ts) ← word ts
  guard (kind == "let" || kind == "var")
  let (name,ts) ← word ts
  let ts ← take [.eq] ts
  if name == "callCount" then
    guard (!s.counter)
    return ({s with counter := true},← take [.number 0,.semi] ts)
  if name == "sequence" then
    guard s.sequence.isNone
    let (n,ts) ← number (← take [.lb] ts)
    return ({s with sequence := some n},← take [.rb,.semi] ts)
  guard (s.fresh name)
  let (p,ts) ← property s ts <|> poison s ts
  return (s.declare name p,← take [.semi] ts)

def declarations : Nat → Scope → Reader Scope
  | 0,_,_ => none
  | n+1,s,ts => do
    if (take [.word "Promise"] ts).isSome || (take [.word "sequence"] ts).isSome then
      return (s,ts)
    let (s,ts) ← declaration s ts
    declarations n s ts

def pushed (s : Scope) : Reader (Option (Nat × Nat)) := fun ts => do
  let some first := s.sequence | return (none,ts)
  let ts ← take [.word "sequence",.dot,.word "push",.lp] ts
  let (n,ts) ← number ts
  return (some (first,n),← take [.rp,.semi] ts)

def inputs (s : Scope) : Nat → Reader (List Async.Value)
  | 0,_ => none
  | n+1,ts => do
    let (name,ts) ← word ts
    let d ← s.find name
    let .method _ := d.property | none
    if let some rest := take [.rb] ts then return ([d.value],rest)
    let (xs,ts) ← inputs s n (← take [.comma] ts)
    return (d.value::xs,ts)

structure Prefix where
  scope : Scope
  sequence : Option (Nat × Nat)
  operation : AsyncPromiseIter.Op
  inputs : List Async.Value

def Prefix.finish (p : Prefix) (client : Client) : File :=
  ⟨p.scope.declarations,p.scope.counter,p.sequence,p.operation,p.inputs,client⟩

def prefixCall : Reader Prefix := fun ts => do
  let (s,ts) ← declarations 13 {} ts
  let (seq,ts) ← pushed s ts
  let ts ← take [.word "Promise",.dot] ts
  let (op,ts) ← operation ts
  let (xs,ts) ← inputs s 8 (← take [.lp,.lb] ts)
  return (⟨s,seq,op,xs⟩,← take [.rp,.dot,.word "then",.lp] ts)

theorem inputs_nonempty {s : Scope} {n : Nat} {ts rest : Tokens} {xs : List Async.Value}
    (ok : inputs s n ts = some (xs,rest)) : ∃ x ys, xs = x::ys := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [inputs] at ok
    obtain ⟨⟨name,tail⟩,_,ok⟩ := Async.bind_some ok
    obtain ⟨d,_,ok⟩ := Async.bind_some ok
    cases d with
    | mk id k p =>
      cases p with
      | missing | poison => cases ok
      | method b =>
        cases close : take [.rb] tail with
        | some rest =>
          simp only [close] at ok
          cases ok; exact ⟨_,_,rfl⟩
        | none =>
          simp only [close] at ok
          obtain ⟨_,_,ok⟩ := Async.bind_some ok
          obtain ⟨⟨_,_⟩,_,ok⟩ := Async.bind_some ok
          cases ok; exact ⟨_,_,rfl⟩

end JsProof.Test262.AsyncThenable

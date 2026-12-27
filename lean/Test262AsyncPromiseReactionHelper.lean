import Test262AsyncPromiseReactionRead

/-!
Programs using promiseHelper.js can capture one or two resolver functions. Names are fixed for these Script bindings. The resolver polarity comes from the positional parameter saved by the executor. One level of nested registration, in a Promise.resolve().then callback, is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open PromiseMethod (take)

structure Slot where
  id : Nat
  name : String
  saved : String
  reject : Bool

def sequenceScope : Scope := {sequence := true}

def saved (id : Nat) (name escaped : String) : Reader Slot := fun ts => do
  let tail ← take [.word name,.eq,.word "new",.word "Promise",.lp] ts
  let ([.save x reject],rest) ← PromiseMethod.executor {globals := [escaped]} tail | none
  guard (x == escaped)
  return (⟨id,name,escaped,reject⟩,← take [.rp] rest)

def readSlots : Reader (List Slot) := fun ts => do
  if let some tail := take [.word "var",.word "sequence",.eq,.lb,.rb,.comma] ts then
    let ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: rest := tail | none
    guard (name == "pResolve" || name == "pReject")
    let (slot,tail) ← saved 0 "p" name rest
    return ([slot],← take [.semi] tail)
  let tail ← take [.word "var",.word "resolveP1",.comma,.word "rejectP2",.comma,
    .word "p1",.comma,.word "p2",.comma,.word "sequence",.eq,.lb,.rb,.semi] ts
  let (a,rest) ← saved 0 "p1" "resolveP1" tail
  let (b,last) ← saved 1 "p2" "rejectP2" (← take [.semi] rest)
  return ([a,b],← take [.semi] last)

def readAction (slots : List Slot) : Reader Action := fun ts => do
  if let some (op,rest) := seqEffect sequenceScope ts then return (.effect op,rest)
  let ⟨.word name,_⟩ :: rest := ts | none
  if let some slot := slots.find? (fun x => x.name == name) then
    let (calls,last) ← links sequenceScope 6 rest
    guard (!calls.isEmpty)
    return (.chain slot.id calls,last)
  let slot ← slots.find? (fun x => x.saved == name)
  let (value,last) ← PromiseMethod.argument {} (← take [.lp] rest)
  let .literal d := value | none
  return (.resolve slot.id (Async.outcome slot.reject (.scalar d)),← take [.semi] last)

def readTop (slots : List Slot) : Nat → Tokens → Option (List Top)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    if let some tail := take [.word "Promise",.dot,.word "resolve",.lp,.rp,.dot,
        .word "then",.lp,.word "function",.lp,.rp,.lc] ts then
      let (code,tail) ← PromiseMethod.block (readAction slots) 16 tail
      let (suffix,rest) ← links sequenceScope 6 (← take [.rp] tail)
      return .later code suffix :: (← readTop slots n rest)
    let (act,rest) ← readAction slots ts
    return .action act :: (← readTop slots n rest)

def sequenceCase (ts : Tokens) : Option Program := do
  let (slots,rest) ← readSlots ts
  let code ← readTop slots 16 rest
  return ⟨slots.map (fun _ => none),code,true,false,none⟩

def readFile (ts : Tokens) : Option Program :=
  callOnObject ts <|> getterTest ts <|> siblings ts <|> sequenceCase ts

def parse (helpers : Bool) (ts : Tokens) : Option Program := do
  let p ← readFile ts
  guard (p.helper == helpers)
  return p

theorem parse_iff {helpers : Bool} {p : Program} {ts : Tokens} :
    parse helpers ts = some p ↔ readFile ts = some p ∧ p.helper = helpers := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := Async.bind_some ok
    obtain ⟨valid,ok⟩ := AsyncPromiseIter.guardSome ok
    cases ok
    exact ⟨read,beq_iff_eq.mp valid⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    change (guard (p.helper == p.helper) >>= fun _ => some p) = some p
    cases p.helper <;> rfl

end JsProof.Test262.AsyncPromiseReaction

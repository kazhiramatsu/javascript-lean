import Test262BinaryExpr

/-!
Read the whole assertion or throw statement, including messages. A
successful 'if (p) throw ...; else { if (q) throw ...; }' has exactly
the same two tests, in order, as the two consecutive guards. There are
no declarations or other statements in those arms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

namespace Read
open ProtoRealm.Read (take)

def fault : Reader Fault
  | ⟨.word "TypeError",_⟩ :: tail => some (.typeError,tail)
  | ⟨.word "RangeError",_⟩ :: tail => some (.rangeError,tail)
  | ⟨.word "ReferenceError",_⟩ :: tail => some (.referenceError,tail)
  | _ => none

def failMessage (s : Bool) : Reader Expr
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (msg,t) ← expr s 2 t
    let rest ← take [.rp,.semi] t
    return (msg,rest)
  | _ => none

def rejection (s : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "if",.lp] ts
  let (p,t) ← expr s 1 t
  let (msg,t) ← failMessage s (← take [.rp,.lc] t)
  return (.rejectIf p msg,← take [.rc] t)

def conditional (s : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (first,tail) ← rejection s ts
  if let some t := take [.word "else",.lc] tail then
    let (second,t) ← rejection s t
    return ([first,second],← take [.rc] t)
  return ([first],tail)

def endAssertion : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => take [.rp,.semi] rest
  | ts => take [.rp,.semi] ts

def callback (s : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let inner ← (take [.word "function",.lp,.rp,.lc] ts <|> do
    let ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: t := ts | none
    return t)
  let start ← match inner with
    | ⟨.word "return",_⟩ :: t :: tail => if t.line then none else some (t :: tail)
    | _ => some inner
  let (v,t) ← expr s 1 start
  let tail ← take [.semi,.rc] t <|> take [.rc] t
  return (v,tail)

def assertion (s : Bool) : Reader Statement
  | ⟨.word "assert",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (arg,t) ← expr s 2 t
    return (.check arg,← endAssertion t)
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: t => do
    if method = "throws" then
      let (e,t) ← fault t
      let (body,t) ← callback s (← take [.comma] t)
      return (.raises e body,← endAssertion t)
    guard (method == "sameValue" || method == "notSameValue")
    let (a,t) ← expr s 2 t
    let (b,t) ← expr s 2 (← take [.comma] t)
    return (.same (method == "sameValue") a b,← endAssertion t)
  | _ => none

def caught (s : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let start ← take [.word "try",.lc] ts
  let (v,t) ← expr s 1 start
  let (msg,t) ← failMessage s (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp] t
  let ⟨.word x,_⟩ :: t := t | none
  guard (Realm.scriptIdentifier x)
  let t ← take [.rp,.lc,.word "if",.lp,.lp,.word x,.word "instanceof"] t
  let (kind,t) ← fault t
  let t ← take [.rp,.word "!==",.word "true",.rp,.lc] t
  let (alternate,t) ← failMessage s t
  return (.caught kind v msg alternate x,← take [.rc,.rc] t)

def declare (s : Bool) : Reader Statement
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t => do
    guard (Realm.scriptIdentifier x)
    if let some t := take [.semi] t then return (.declare x none,t)
    let (v,t) ← expr s 2 (← take [.eq] t)
    return (.declare x (some v),← take [.semi] t)
  | _ => none

def one (s : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  if let ⟨.word "if",_⟩ :: _ := ts then return ← conditional s ts
  let (st,t) ← match ts with
    | ⟨.word "try",_⟩ :: _ => caught s ts
    | ⟨.word "assert",_⟩ :: _ => assertion s ts
    | ⟨.word "var",_⟩ :: _ => declare s ts
    | ⟨.str _,_⟩ :: _ => none
    | _ => do
      let (v,t) ← expr s 1 ts
      some (Statement.evaluate v,← take [.semi] t)
  return ([st],t)

def program (s : Bool) : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,first :: tail => do
    let (steps,t) ← one s (first :: tail)
    return steps ++ (← program s fuel t)

end Read

def parse (strict : Bool) (ts : Tokens) : Option Program :=
  Read.program strict (ts.length+1) ts

inductive Parsed (strict : Bool) : Tokens → Program → Prop where
  | done : Parsed strict [] []
  | step : Read.one strict (t :: ts) = some (head,tail) →
      Parsed strict tail more → Parsed strict (t :: ts) (head ++ more)

theorem parsed (ok : parse s ts = some p) : Parsed s ts p := by
  unfold parse at ok
  generalize ts.length + 1 = n at ok
  induction n generalizing ts p with
  | zero => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok; exact .done
    | cons t ts =>
      rw [Read.program] at ok
      cases h : Read.one s (t::ts) with
      | none => rw [h] at ok; cases ok
      | some pair =>
        obtain ⟨first,tail⟩ := pair
        rw [h] at ok
        change (do let rest ← Read.program s n tail; some (first ++ rest)) = _ at ok
        cases more : Read.program s n tail with
        | none => rw [more] at ok; cases ok
        | some rest =>
          rw [more] at ok
          cases ok
          exact .step h (ih more)

theorem Parsed.unique (p : Parsed s ts a) (q : Parsed s ts b) : a = b := by
  induction p generalizing b with
  | done => cases q; rfl
  | step h _ ih =>
    cases q with
    | step other after =>
      rw [h] at other
      cases other
      rw [ih after]

end JsProof.Test262.BinaryScript

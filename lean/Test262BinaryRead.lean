import Test262BinaryStatement

/-!
Catch paths distinguish the mandatory throw before a failure sentinel
from an optional catch following an ordinary expression. Both the
positive and negative comparisons use the same catch binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)


namespace Read
open ProtoRealm.Read (take)

def handler (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.rc,.word "catch",.lp] ts
  let ⟨.word x,_⟩ :: t := t | none
  guard (Realm.scriptIdentifier x)
  return (x,← take [.rp,.lc,.word "if",.lp] t)

def nativeHandler (s : Bool) (x : String) (ts : Tokens) : Option (Fault × Expr × Tokens) := do
  let t ← take [.lp,.word x,.word "instanceof"] ts
  let (kind,t) ← fault t
  let t ← take [.rp,.word "!==",.word "true",.rp,.lc] t
  let (alternate,t) ← failMessage s t
  return (kind,alternate,← take [.rc,.rc] t)

def textGuard (s : Bool) (x : String) (positive : Bool) (ts : Tokens) :
    Option (Text × Expr × Tokens) := do
  let t ← take [.word x,if positive then .same else .word "!=="] ts
  let ⟨.str text,_⟩ :: t := t | none
  let (msg,t) ← failMessage s (← take [.rp,.lc] t)
  return (text,msg,← take [.rc] t)

def literalHandler (s : Bool) (x : String) (ts : Tokens) :
    Option (Fault × Expr × Tokens) := do
  let (text,msg,t) ← textGuard s x false ts
  return (.thrown (.primitive (.text text)),msg,← take [.rc] t)

def twoGuards (s : Bool) (x : String) (ts : Tokens) :
    Option (Fault × Expr × Tokens) := do
  let (forbidden,_,t) ← textGuard s x true ts
  let t ← take [.word "else",.lc,.word "if",.lp] t
  let (required,msg,t) ← textGuard s x false t
  guard (decide (forbidden ≠ required))
  return (.thrown (.primitive (.text required)),msg,← take [.rc,.rc] t)

-- Both catch branches unconditionally fail. The only passing path is
-- therefore the false branch of the original test in the try block.
def protectedIf (s : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let (st,t) ← rejection s ts
  let (x,t) ← handler t
  let (_,_,t) ← textGuard s x true t
  let (_,t) ← failMessage s (← take [.word "else",.lc] t)
  return (st,← take [.rc,.rc] t)

def caught (s : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let start ← take [.word "try",.lc] ts
  if let ⟨.word "if",_⟩ :: _ := start then return ← protectedIf s start
  guard (statementStart start)
  let (v,t) ← expr s 1 start
  let t ← take [.semi] t
  let (msg,t) ← match t with
    | ⟨.word "throw",_⟩ :: _ => do
      let (msg,rest) ← failMessage s t
      pure (some msg,rest)
    | _ => some (none,t)
  let (x,t) ← handler t
  let (kind,alternate,t) ← nativeHandler s x t <|> literalHandler s x t <|> twoGuards s x t
  match msg with
  | some m => return (.caught kind v m alternate x,t)
  | none => return (.tolerated kind v alternate x,t)

theorem ordered_guard {forbidden required : Text} (different : forbidden ≠ required) (actual : Text) :
    (actual ≠ forbidden ∧ actual = required) ↔ actual = required := by
  refine ⟨fun h => h.2,?_⟩
  intro h
  subst actual
  exact ⟨Ne.symm different,rfl⟩

def declare (s : Bool) : Reader Statement
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t => do
    guard (Realm.scriptIdentifier x)
    if let some t := take [.semi] t then return (.declare x none,t)
    let (v,t) ← expr s 2 (← take [.eq] t)
    return (.declare x (some v),← take [.semi] t)
  | _ => none

def one (s : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  if let ⟨.word "if",_⟩ :: _ := ts then return ← conditional s ts
  if let ⟨.word name,_⟩ :: _ := ts then
    if FunctionText.recognizes name then
      let (decl,t) ← hoisted s ts
      return ([decl],t)
  let (st,t) ← match ts with
    | ⟨.word "try",_⟩ :: _ => caught s ts
    | ⟨.word "assert",_⟩ :: _ => assertion s ts
    | ⟨.word "var",_⟩ :: _ => declare s ts
    | ⟨.str _,_⟩ :: _ => none
    | _ => do
      guard (statementStart ts)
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

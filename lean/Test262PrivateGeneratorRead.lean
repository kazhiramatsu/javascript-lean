import Test262PrivateGeneratorLex

/-!
Only an unescaped static generator with a single forwarded parameter
can bind a private method. The public getter reads through its receiver.
Other methods and literal instance fields use the public-field reader.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

structure Method where
  label : String
  param : String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Getter where
  name : String
  label : String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Members where
  methods : List Method := []
  getters : List Getter := []
  publicMethods : List Element := []
  fields : List Fields.Item := []
  deriving Repr, DecidableEq, Lean.ToExpr

def Members.finish (m : Members) : Members :=
  ⟨m.methods.reverse,m.getters.reverse,m.publicMethods.reverse,m.fields.reverse⟩

def Members.valid (m : Members) : Bool :=
  !m.methods.isEmpty && !m.getters.isEmpty &&
  m.getters.all (fun g => m.methods.any (fun entry => entry.label == g.label)) &&
  m.fields.all (fun item => !item.isStatic)

structure Subject where
  cls : String
  expression : Bool
  members : Members
  instanceName : String
  deriving Repr, DecidableEq, Lean.ToExpr

def Subject.decl (s : Subject) : ClassDecl := ⟨s.cls,none,s.members.publicMethods⟩

def front : Nat → Tokens → Fields.Tokens × Tokens
  | 0, ts => ([],ts)
  | n+1, .visible t :: tail =>
    let (first,rest) := front n tail
    (t :: first,rest)
  | _+1, ts => ([],ts)

theorem front_source (n : Nat) (ts : Tokens) :
    ts = (front n ts).1.map Token.visible ++ (front n ts).2 := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => rfl
    | cons head rest =>
      cases head with
      | hidden => rfl
      | visible t => exact congrArg (List.cons (Token.visible t)) (ih rest)

def eat (k : Kind) : Tokens → Option Tokens
  | .visible t :: ts => if k = t.kind then some ts else none
  | _ => none

def close (ts : Tokens) : Option Tokens := eat .rc ((eat .semi ts).getD ts)

def yieldTail (param : String) : Tokens → Option Tokens
  | .visible ⟨.star,false⟩ :: .visible ⟨.word variableName,_⟩ :: ts =>
    if param = variableName then close ts else none
  | _ => none

theorem no_yield_break (param : String) (rest : Tokens) :
    yieldTail param (.visible ⟨.star,true⟩ :: rest) = none := rfl

def method (ts : Tokens) : Option (Method × Tokens) := do
  let ts ← eat .star (← eat (.word "static") ts)
  let .hidden label _ :: tail := ts | none
  guard (label != "constructor")
  let .visible ⟨.word param,_⟩ :: tail ← eat .lp tail | none
  guard (Realm.available param)
  let tail ← eat (.word "yield") (← eat .lc (← eat .rp tail))
  return (⟨label,param⟩,← yieldTail param tail)

def returnTail : Tokens → Option (String × Tokens)
  | .visible ⟨.word "this",false⟩ :: .visible ⟨.dot,_⟩ :: .hidden name _ :: ts => do
    return (name,← close ts)
  | _ => none

theorem no_return_break (rest : Tokens) :
    returnTail (.visible ⟨.word "this",true⟩ :: rest) = none := rfl

def getter (ts : Tokens) : Option (Getter × Tokens) := do
  let ts ← eat (.word "get") (← eat (.word "static") ts)
  let .visible tok :: tail := ts | none
  let (name,_) ← Fields.identName [tok]
  let key ← nameKey name
  guard (Fields.ordinary key)
  let body ← eat .lc (← eat .rp (← eat .lp tail))
  let (label,tail) ← returnTail (← eat (.word "return") body)
  return (⟨name,label⟩,tail)

def ordinary (m : Members) (ts : Tokens) : Option (Members × Tokens) := do
  let (plain,tail) := front 24 ts
  if let some (member,rest) := Fields.readMethod plain then
    return ({m with publicMethods := member :: m.publicMethods},rest.map Token.visible ++ tail)
  let (field,rest) ← Fields.readField plain
  guard (!field.isStatic)
  return ({m with fields := field :: m.fields},rest.map Token.visible ++ tail)

def readMembers (m : Members) : Nat → Tokens → Option (Members × Tokens)
  | _, .visible ⟨.rc,_⟩ :: rest => some (m.finish,rest)
  | 0, _ => none
  | n+1, .visible ⟨.semi,_⟩ :: rest => readMembers m n rest
  | n+1, ts => do
    if let some (gen,rest) := method ts then
      return ← readMembers {m with methods := gen :: m.methods} n rest
    if let some (g,rest) := getter ts then
      return ← readMembers {m with getters := g :: m.getters} n rest
    let (next,rest) ← ordinary m ts
    readMembers next n rest

private def header : Tokens → Option (String × Bool × Tokens)
  | .visible ⟨.word "class",_⟩ :: .visible ⟨.word name,_⟩ ::
      .visible ⟨.lc,_⟩ :: ts => some (name,false,ts)
  | .visible ⟨.word tag,_⟩ :: .visible ⟨.word name,_⟩ ::
      .visible ⟨.assign,_⟩ :: .visible ⟨.word "class",_⟩ :: .visible ⟨.lc,_⟩ :: ts => do
    guard (tag = "var" ∨ tag = "let" ∨ tag = "const")
    return (name,true,ts)
  | _ => none

def subject (ts : Tokens) : Option (Subject × Fields.Tokens) := do
  let (cls,expression,ts) ← header ts
  guard (Fields.classBinding cls)
  let (members,tail) ← readMembers {} 64 ts
  guard members.valid
  let tail ← visible tail
  let tail ← if expression then Fields.statementEnd tail
    else some ((Fields.eat .semi tail).getD tail)
  let (name,tail) ← Fields.binding tail
  guard (Realm.available name)
  let tail ← Fields.eat (.word cls) (← Fields.eat (.word "new") tail)
  let rest ← Fields.eat .rp (← Fields.eat .lp tail)
  return (⟨cls,expression,members,name⟩,← Fields.statementEnd rest)
end JsProof.Test262.Classes.PrivateGenerator

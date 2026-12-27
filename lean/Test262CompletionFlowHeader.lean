import Test262CompletionFlowEvaluate

/-!
Only declared names can be read or assigned. Declarations have
function scope within these eval bodies and are collected before
execution. For-of accepts fresh dense array literals of up to one
value. For-in accepts nullish values and two ordinary object shapes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open AsyncFromSync (take tight numberToken)
open JsProof.Test262.Runtime (Lexeme)

def variableName (name : String) : Bool :=
  ["a","b","c","d","e","f","g","h","i","j","run","runA","runB",
   "count","count1","count2"].contains name && Realm.available name

def declared : Tokens → List String
  | [] => []
  | t :: ts =>
    match t.lexeme,ts with
    | .word "var",⟨.word x,_⟩ :: _ => x :: declared ts
    | _,_ => declared ts

structure Context where
  strict : Bool
  names : List String
  inLoop : Bool := false
  inCase : Bool := false
  labels : List String := []
  looping : List String := []

abbrev Parser := Context → Reader Statement

def Context.name (ctx : Context) : Reader String
  | ⟨.word n,_⟩ :: ts => do
    guard (variableName n && ctx.names.contains n)
    return (n,ts)
  | _ => none

def condition (ctx : Context) (ts : Tokens) : Option (Condition × Tokens) := do
  match literal ts with
  | some (v,ts) => pure (.literal v,ts)
  | none =>
    let (x,ts) ← ctx.name ts
    match ts with
    | ⟨.word "<",_⟩ :: more =>
      let (n,us) ← numberToken more
      guard (n ≤ 1000)
      pure (.lessThan x n,us)
    | ⟨.word "-=",_⟩ :: ⟨.number 1,_⟩ :: more => pure (.subtractOne x,more)
    | _ => pure (.variable x,ts)

def assignment (x : String) (ts : Tokens) : Option (Mutation × Tokens) := do
  let (v,ts) ← literal (← take [.eq] ts)
  return (.assign x v,ts)

def optionalInitial (ctx : Context) (ts : Tokens) : Option (Mutation × Tokens) := do
  match take [.word "var"] ts with
  | none => pure (.none,ts)
  | some more =>
    let (x,ts) ← ctx.name more
    match take [.semi] ts with
    | some tail => pure (.none,tail)
    | none =>
      let (init,us) ← assignment x ts
      pure (init,← take [.semi] us)

def update (ctx : Context) : Reader Mutation
  | ⟨.rp,l⟩ :: ts => some (.none,⟨.rp,l⟩ :: ts)
  | ⟨.increment,_⟩ :: ts => do
    let (x,ts) ← ctx.name ts
    return (.increment x,ts)
  | ts => do
    let (x,ts) ← ctx.name ts
    assignment x ts

def enumeration : Reader Collection
  | ⟨.word "in",_⟩ :: ⟨.word "undefined",_⟩ :: ts => some (.nullish .undef,ts)
  | ⟨.word "in",_⟩ :: ⟨.word "null",_⟩ :: ts => some (.nullish .null,ts)
  | ⟨.word "in",_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.object [],ts)
  | ⟨.word "in",_⟩ :: ⟨.lc,_⟩ :: ⟨.word "x",_⟩ :: ⟨.colon,_⟩ ::
      ⟨.number 0,_⟩ :: ⟨.rc,_⟩ :: ts => some (.object ["x"],ts)
  | ⟨.word "of",_⟩ :: ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: ts => some (.array [],ts)
  | ⟨.word "of",_⟩ :: ⟨.lb,_⟩ :: ts => do
    let (v,ts) ← literal ts
    return (.array [v],← take [.rb] ts)
  | _ => none

inductive Header where
  | items (name : String) (input : Collection)
  | counted (setup : Mutation) (test : Condition) (advance : Mutation)

def counted (ctx : Context) (init : Mutation) (ts : Tokens) : Option (Header × Tokens) := do
  let (cond,ts) ← condition ctx (← take [.semi] ts)
  let (change,ts) ← update ctx (← take [.semi] ts)
  return (.counted init cond change,← take [.rp] ts)

def header (ctx : Context) (ts : Tokens) : Option (Header × Tokens) := do
  let ts ← take [.lp] ts
  if (take [.semi] ts).isSome then counted ctx .none ts
  else
    let (x,ts) ← ctx.name ((take [.word "var"] ts).getD ts)
    match enumeration ts with
    | some (items,us) => pure (.items x items,← take [.rp] us)
    | none =>
      let (init,us) ← assignment x ts
      counted ctx init us

def forLoop (inner : Parser) (ctx : Context) (ts : Tokens) : Option (Statement × Tokens) := do
  let (h,ts) ← header ctx ts
  let (body,ts) ← inner {ctx with inLoop := true} ts
  match h with
  | .items x feed => pure (.each x feed body,ts)
  | .counted init test change => pure (.loop init test change body,ts)

end JsProof.Test262.Completions.Flow

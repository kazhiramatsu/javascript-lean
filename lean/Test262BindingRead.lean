import Test262BindingExpressions

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

namespace Read

-- Keep the BoundNames list along with the pattern. In this fragment
-- parameter lists are non-simple, so duplicate names are forbidden.
abbrev Parsed := Pattern × List String
-- Binding and assignment patterns share the same nested list grammar.
-- Assignment can also target an existing property and use effectful
-- defaults. No member reference is admitted by the binding reader.
structure PatternMode where
  value : Reader Expr := expr
  name : String → Bool := variableName
  allowMember : Bool := false

def defaultFor (g : PatternMode) (info : Parsed) : Reader Parsed
  | ⟨.eq,_⟩ :: ts => do
    let (value,ts) ← g.value ts
    return ((.fallback info.1 value,info.2),ts)
  | ts => some (info,ts)

def fallback := defaultFor {}

def objectEntry (g : PatternMode) (read : Reader Parsed) (ts : Tokens) : Option (Parsed × Tokens) := do
  let (k, simple, rest) ← (match ts with
    | ⟨.lb,_⟩ :: xs => do
      let (x,⟨.rb,_⟩ :: rest) ← g.value xs | none
      return (Property.computed x, none, rest)
    | ⟨.word x,_⟩ :: rest => do
      guard (fieldName x)
      return (Property.key (.name x), some x, rest)
    | _ => do
      let (name,rest) ← key ts
      return (Property.key name, none, rest))
  let (info, more) ← (match rest with
    | ⟨.colon,_⟩ :: xs => read xs
    | _ => do
      let some name := simple | none
      guard (g.name name)
      return ((Pattern.bind name,[name]), rest))
  let ((pat,names),tail) ← defaultFor g info more
  return ((.property k pat,names),tail)

def part (g : PatternMode) (read : Reader Parsed) (object : Bool) (ts : Tokens) : Option (Parsed × Tokens) := do
  if object then return ← objectEntry g read ts
  let (info, rest) ← read ts
  defaultFor g info rest

def parts (g : PatternMode) (read : Reader Parsed) (object : Bool) (stop : Runtime.Lexeme) :
    Nat → Reader (List Parsed)
  | 0, _ => none
  | _+1, [] => none
  | n+1, t :: ts => do
    if t.lexeme = stop then return ([],ts)
    if t.lexeme = .word "..." then
      let ((p,names),last :: rest) ← read ts | none
      guard (last.lexeme = stop)
      if object then
        match p with
        | .bind _ => pure ()
        | .member .. => guard g.allowMember
        | _ => none
      return ([(.rest p,names)],rest)
    if t.lexeme = .comma then
      guard (!object)
      let (more,rest) ← parts g read object stop n ts
      return ((.hole,[]) :: more,rest)
    let (info, k :: tail) ← part g read object (t :: ts) | none
    if k.lexeme = stop then return ([info],tail)
    guard (k.lexeme = .comma)
    let (more,rest) ← parts g read object stop n tail
    return (info :: more,rest)

def patternAt : Nat → Reader Parsed
  | 0, _ => none
  | n+1, ⟨.lb,_⟩ :: ts => do
    let (ps,tail) ← parts {} (patternAt n) false .rb (ts.length+1) ts
    return ((.array (ps.map Prod.fst),ps.flatMap Prod.snd),tail)
  | n+1, ⟨.lc,_⟩ :: ts => do
    let (ps,tail) ← parts {} (patternAt n) true .rc (ts.length+1) ts
    return ((.object (ps.map Prod.fst),ps.flatMap Prod.snd),tail)
  | _+1, ts => do
    let (x,ts) ← variableId ts
    return ((.bind x,[x]),ts)

def candidate (ts : Tokens) : Option (Parsed × Tokens) := do
  let t :: _ := ts | none
  guard (t.lexeme = .lb || t.lexeme = .lc)
  patternAt 10 ts

def pattern (ts : Tokens) : Option (Parsed × Tokens) :=
  match candidate ts with
  | some (p,rest) => if distinct p.2 then some (p,rest) else none
  | none => none

theorem bound_unique {ts parsed rest} (h : pattern ts = some (parsed,rest)) :
    distinct parsed.2 = true := by
  rw [pattern] at h
  cases step : candidate ts with
  | none => rw [step] at h; cases h
  | some pair =>
    obtain ⟨p,xs⟩ := pair
    rw [step] at h
    change (if distinct p.2 then some (p,xs) else none) = _ at h
    by_cases ok : distinct p.2 = true
    · rw [ite_eq_left ok] at h
      cases h
      exact ok
    · rw [ite_eq_right ok] at h
      cases h

end Read

end JsProof.Test262.Destructuring

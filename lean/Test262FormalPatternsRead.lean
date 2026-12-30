import Test262FormalPatternsChoice

/-!
Check the full parameter syntax before projecting to metadata. Both an illegal rest initializer and a comma following a rest item reject. Duplicated bound names reject even in a declaration later replaced by the same function name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

abbrev lex := Destructuring.lexAll

theorem scanned (ok : lex b = .ok ts) : Destructuring.Scanned false (bytes b) ts := by
  unfold lex Destructuring.lexAll at ok
  dsimp only at ok
  cases step : Destructuring.scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact Destructuring.scan_sound step

def value : Reader Destructuring.Expr
  | ⟨.number n,_⟩::t => some (.atom (.const (.num n)),t)
  | ts => do
    let (x,t) ← variableId ts
    pure (.atom (.read x),t)

def grammar : Destructuring.Read.PatternMode := {value}

/-- The shared list readers enforce rest placement, array elisions,
property binding and nested defaults. Limit the initializer expression
grammar to a literal or reference. Neither executes here. -/
def binding : Nat → Reader Destructuring.Read.Parsed
  | 0, _ => none
  | n+1, ⟨.lb,_⟩::t => do
    let (ps,t) ← Destructuring.Read.parts grammar (binding n) false .rb 32 t
    pure ((.array (ps.map Prod.fst),ps.flatMap Prod.snd),t)
  | n+1, ⟨.lc,_⟩::t => do
    let (ps,t) ← Destructuring.Read.parts grammar (binding n) true .rc 32 t
    pure ((.object (ps.map Prod.fst),ps.flatMap Prod.snd),t)
  | _+1, ts => do
    let (x,t) ← variableId ts
    pure ((.bind x,[x]),t)

def head (ts : Tokens) : Option (Head × Tokens) := do
  let ((target,ids),t) ← binding 16 ts
  match target with
  | .array _ => pure (.array ids,t)
  | .object _ => pure (.object ids,t)
  | .bind x => pure (.id x,t)
  | _ => none

def defaultValue : Reader (Option Defaults.Initializer)
  | ⟨.eq,_⟩::⟨.number n,_⟩::t => some (some (.atom (.constant (.num n))),t)
  | ⟨.eq,_⟩::ts => do
    let (x,t) ← variableId ts
    pure (some (.atom (.localRef x)),t)
  | ts => some (none,ts)

def params : Nat → Reader Params
  | 0,_ => none
  | _+1, ⟨.rp,_⟩::t => some (⟨[],none⟩,t)
  | _+1, ⟨.word "...",_⟩::ts => do
    let (r,t) ← head ts
    pure (⟨[],some r⟩,← take [.rp] t)
  | n+1, ts => do
    let (target,t) ← head ts
    let (init,t) ← defaultValue t
    let first : Single := ⟨target,init⟩
    if let some t := take [.rp] t then return (⟨[first],none⟩,t)
    let (rest,t) ← params n (← take [.comma] t)
    pure (⟨first::rest.ordinary,rest.rest⟩,t)

def formals (ts : Tokens) : Option (Params × Tokens) := do
  let (ps,t) ← params 32 (← take [.lp] ts)
  guard ps.valid
  pure (ps,t)

def declaration (ts : Tokens) : Option (Declaration × Tokens) := do
  let (x,t) ← variableId (← take [.word "function"] ts)
  let (ps,t) ← formals t
  pure ((x,ps),← take [.lc,.rc] t)

def expression (ts : Tokens) : Option ((GeneratorArity.Kind × Bool × Params) × Tokens) := do
  let (asyncFn,t) ← if let some u := take [.word "async"] ts then
      do pure (true,← AsyncFromSync.tight u)
    else pure (false,ts)
  if let some u := take [.word "function"] t then
    let (kind,u) := match take [.star] u with
      | some u => (GeneratorArity.Kind.generator,u)
      | none => (.function,u)
    let (ps,u) ← formals u
    return ((kind,asyncFn,ps),← take [.lc,.rc] u)
  let (ps,t) ← formals t
  pure ((.arrow,asyncFn,ps),← take [.arrow,.lc,.rc] (← AsyncFromSync.tight t))

/-- The left operand may be a bare async function expression. An arrow
without enclosing parentheses would not have the same parse as a member base. -/
def lengthSubject : Reader (GeneratorArity.Kind × Bool × Params)
  | ⟨.lp,_⟩::ts => do
    let (subject,t) ← expression ts
    pure (subject,←take [.rp] t)
  | ts => do
    let ((.function,true,ps),t) ← expression ts | none
    pure ((.function,true,ps),t)

def test (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ((kind,asyncFn,ps),t) ← lengthSubject t
  let t ← take [.dot,.word "length",.comma] t
  let (n,t) ← AsyncFromSync.numberToken t
  pure (⟨kind,asyncFn,ps,n⟩,← take [.rp,.semi] t)

def many (read : Reader α) : Nat → Tokens → Option (List α)
  | 0,_ => none
  | n+1,ts => do
    let (p,t) ← read ts
    if t.isEmpty then return [p]
    pure (p::(← many read n t))

end JsProof.Test262.FormalPatterns

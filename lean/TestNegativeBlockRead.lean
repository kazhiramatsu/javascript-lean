import TestNegativeBlockGrammar

/-!
The tokenizer is shared with the Module profile, but the parse goal is Script.
HTML comments have different rules in that goal. The reader gives up on both
HTML delimiters. In a single statement position, `let` or `using` followed by
a line terminator could be an expression statement. The declaration witness
requires the binding name on the same line in both positions.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.BlockErrors

open ModuleErrors (Tokens group)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

def scriptToken : ModuleErrors.Token → Bool
  | .htmlOpen | .htmlClose => false
  | _ => true

def tokens (body : List Char) : Option Tokens := do
  let ts ← ModuleErrors.scan 160 body
  guard (ts.all scriptToken)
  return ts

theorem tokens_sound {body ts} (ok : tokens body = some ts) :
    ModuleErrors.Scanned body ts ∧ ∀ t, t ∈ ts → scriptToken t = true := by
  unfold tokens at ok
  cases first : ModuleErrors.scan 160 body with
  | none => rw [first] at ok; cases ok
  | some xs =>
    rw [first] at ok
    change (do guard (xs.all scriptToken); return xs) = some ts at ok
    cases html : xs.all scriptToken with
    | false => rw [html] at ok; cases ok
    | true =>
      rw [html] at ok
      cases ok
      exact ⟨ModuleErrors.scan_sound first, ModuleErrors.all_iff.mp html⟩

private def endDecl : Tokens → Option Tokens
  | .mark ';' :: rest => some rest
  | .mark '}' :: rest => some (.mark '}' :: rest)
  | [] => some []
  | _ => none

private def initializer : Tokens → Option Tokens
  | .mark '=' :: .digit :: rest | .mark '=' :: .word _ _ :: rest
  | .mark '=' :: .quoted _ _ :: rest => endDecl rest
  | .mark '=' :: .mark '{' :: .mark '}' :: rest
  | .mark '=' :: .mark '[' :: .mark ']' :: rest => endDecl rest
  | xs => endDecl xs

private def simple (kind : Kind) : Tokens → Option (Binding × Tokens)
  | .word w false :: rest => do
    guard (!Names.reserved w.text)
    return (⟨kind, w.text⟩, ← initializer rest)
  | _ => none

private def hoisted (kind : Kind) : Tokens → Option (Binding × Tokens)
  | .word w _ :: .mark '(' :: .mark ')' :: .mark '{' :: .mark '}' :: rest =>
    some (⟨kind, w.text⟩, rest)
  | _ => none

def declaration (asyncCtx : Bool) : Tokens → Option (Binding × Tokens)
  | .word kw _ :: more => do
    if kw.raw "var" then return ← simple .varDecl more
    if kw.raw "let" || kw.raw "const" then return ← simple .lexical more
    if kw.raw "using" then return ← simple .resource more
    if kw.raw "await" && asyncCtx then
      let .word kw2 false :: rest := more | none
      guard (kw2.raw "using")
      return ← simple .resource rest
    if kw.raw "class" then
      let .word w _ :: .mark '{' :: .mark '}' :: rest := more | none
      return (⟨.classDecl, w.text⟩, rest)
    if kw.raw "async" then
      let .word fn false :: args := more | none
      guard (fn.raw "function")
      return ← hoisted .otherFunction (ModuleErrors.skipStar args)
    guard (kw.raw "function")
    match more with
    | .mark '*' :: rest => hoisted .otherFunction rest
    | _ => hoisted .ordinary more
  | _ => none

private def clause : Tokens → Option Tokens
  | .word kw _ :: .digit :: .mark ':' :: tail
  | .word kw _ :: .word _ _ :: .mark ':' :: tail
  | .word kw _ :: .quoted _ _ :: .mark ':' :: tail =>
    if kw.raw "case" then some tail else none
  | .word kw _ :: .mark ':' :: tail => if kw.raw "default" then some tail else none
  | _ => none

/-- A statement list is read up to its closing brace. `case` and `default`
    stay in one scope. Only a nested brace pair can change the visibility of
    a name inside the same list. No unknown item is ever traversed. -/
def entries : Nat → Bool → Bool → Tokens → Option (List Binding × Tokens)
  | 0, _, _, _ => none
  | _ + 1, _, _, .mark '}' :: rest => some ([], rest)
  | n + 1, asyncCtx, cases, .mark ';' :: rest => entries n asyncCtx cases rest
  | n + 1, asyncCtx, cases, .mark '{' :: rest => do
    let (inside, rest) ← entries n asyncCtx false rest
    let (tail, rest) ← entries n asyncCtx cases rest
    return (exposed inside ++ tail, rest)
  | n + 1, asyncCtx, cases, ts => do
    if cases then
      if let some more := clause ts then return ← entries n asyncCtx true more
    let (item, more) ← declaration asyncCtx ts
    let (tail, rest) ← entries n asyncCtx cases more
    return (item :: tail, rest)

private def names (asyncCtx : Bool) : Tokens → Option Claim
  | .mark '{' :: body => do
    let (xs, _) ← entries 32 asyncCtx false body
    return .names .block xs
  | .word kw _ :: tail => do
    guard (kw.raw "switch")
    let .mark '{' :: body ← group tail | none
    let head ← clause body
    let (xs, _) ← entries 32 asyncCtx true head
    return .names .switchBody xs
  | _ => none

private def removeLabels : Tokens → Tokens
  | .word _ _ :: .mark ':' :: rest => removeLabels rest
  | ts => ts

private def placed (asyncCtx : Bool) (slot : Slot) (ts : Tokens) : Option Claim := do
  let (actual, tokens) := match ts with
    | .word _ _ :: .mark ':' :: _ => (Slot.nestedLabel, removeLabels ts)
    | _ => (slot, ts)
  let (d, _) ← declaration asyncCtx tokens
  return .placed actual d.kind

private def branch (asyncCtx : Bool) (ts : Tokens) : Option Claim :=
  match ts with
  | .mark ';' :: .word alt _ :: more
  | .mark '{' :: .mark '}' :: .word alt _ :: more => do
    guard (alt.raw "else")
    placed asyncCtx .conditional more
  | _ => placed asyncCtx .conditional ts

def single (asyncCtx : Bool) : Tokens → Option Claim
  | .word _ _ :: .mark ':' :: rest => do
    let (d, _) ← declaration asyncCtx (removeLabels rest)
    return .placed .label d.kind
  | .word kw _ :: more => do
    if kw.raw "if" then return ← branch asyncCtx (← group more)
    if kw.raw "with" then return ← placed asyncCtx .withBody (← group more)
    if kw.raw "do" then return ← placed asyncCtx .loop more
    if kw.raw "while" then return ← placed asyncCtx .loop (← group more)
    guard (kw.raw "for")
    let head := if asyncCtx then ModuleErrors.skipKeyword "await" more else more
    placed asyncCtx .loop (← group head)
  | _ => none

/-- In a function body a leading quoted expression statement can be skipped
    without inferring strictness. An escaped directive is harmless here. -/
def startBody (ts : Tokens) : Option (Bool × Tokens) := do
  let tokens := match ts with
    | .mark '(' :: tail => tail
    | _ => ts
  let .word kw _ :: rest := tokens | none
  let asyncCtx := kw.raw "async"
  let args ← if asyncCtx then do
      let .word fn false :: tail := rest | none
      guard (fn.raw "function")
      some tail
    else do
      guard (kw.raw "function")
      some rest
  let .mark '(' :: .mark ')' :: .mark '{' :: body :=
      ModuleErrors.optionalName (ModuleErrors.skipStar args) | none
  match body with
  | .quoted _ _ :: .mark ';' :: more => some (asyncCtx, more)
  | _ => some (asyncCtx, body)

def observe (ts : Tokens) : Option Claim := do
  let (asyncCtx, body) := (startBody ts).getD (false, ts)
  names asyncCtx body <|> single asyncCtx body

def recognize (body : List Char) : Option Claim := (tokens body).bind observe

theorem recognize_sound {body claim} (ok : recognize body = some claim) :
    ∃ ts, ModuleErrors.Scanned body ts ∧ (∀ t, t ∈ ts → scriptToken t = true) ∧
      observe ts = some claim := by
  unfold recognize at ok
  cases seen : tokens body with
  | none => rw [seen] at ok; cases ok
  | some ts =>
    rw [seen] at ok
    exact ⟨ts, (tokens_sound seen).1, (tokens_sound seen).2, ok⟩

end JsProof.Test262.Negative.BlockErrors

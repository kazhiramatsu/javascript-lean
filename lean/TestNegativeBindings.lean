import TestNegativeBindingRead

/-!
Anchored syntax witnesses for binding, formal-parameter and method errors.
ECMAScript 2025 §§11.2, 12.7, 13.1, 14.3.3 and 15.1–15.9.

The lexical window need not include all following statements. The observation
must be fixed by an actual delimiter, with every later byte retained in the
same source. No query searches arbitrary source text for a matching fragment.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Bindings

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

abbrev Facts := List Observation

private def bound (ctx : Context) (names : List String) : Facts :=
  names.map fun n => .name ctx true n

private def methodNames (ctx : Context) (form : Formals) : Facts :=
  bound ctx (boundNames form.parameters) ++ form.operands.map fun n => .name ctx false n

private def declaration (w : Names.Spelled) : Bool := w.raw "const" || w.raw "let" || w.raw "var"

private def declarationFacts (ctx : Context) (inLoop : Bool) (ts : Tokens) : Option Facts := do
  let .word kw :: tail := ts | none
  guard (declaration kw)
  let (b, rest) ← binding tail
  match rest with
  | .mark '=' :: _ => pure ()
  | .word op :: _ => guard (inLoop && (op.raw "of" || op.raw "in"))
  | _ => none
  let lexical := if kw.raw "var" then [] else [Observation.lexical b.names]
  return b.rules ++ lexical ++ bound ctx b.names

private def loop (ctx : Context) : Tokens → Option Facts
  | .word kw :: .mark '(' :: xs => do
    guard (kw.raw "for")
    declarationFacts ctx true xs
  | .word kw :: .word aw :: .mark '(' :: xs => do
    guard (kw.raw "for" && ctx.asynchronous && aw.raw "await")
    declarationFacts ctx true xs
  | _ => none

private def caught (ctx : Context) : Tokens → Option Facts
  | .word kw :: .mark '(' :: xs => do
    guard (kw.raw "catch")
    let (b, .mark ')' :: .mark '{' :: _) ← binding xs | none
    return b.rules ++ bound ctx b.names
  | _ => none

private def tryCatch (ctx : Context) : Tokens → Option Facts
  | .word kw :: .mark '{' :: .mark '}' :: xs => do
    guard (kw.raw "try")
    caught ctx xs
  | .word kw :: .mark '{' :: .word verb :: xs => do
    guard (kw.raw "try" && verb.raw "throw")
    let after ← match xs with
      | .mark '[' :: .mark ']' :: rest => some rest
      | .mark '[' :: .digit _ :: .mark ',' :: .digit _ :: .mark ',' ::
          .digit _ :: .mark ']' :: rest => some rest
      | _ => none
    let .mark ';' :: .mark '}' :: tail := after | none
    caught ctx tail
  | _ => none

private def directive : Tokens → Bool × Tokens
  | .directive :: .mark ';' :: tail => (true, tail)
  | .directive :: .mark '}' :: tail => (true, .mark '}' :: tail)
  | ts => (false, ts)

private def bodyFacts (ctx : Context) (superAllowed : Bool) (ts : Tokens) : Facts :=
  match ts with
  | .word kw :: .word name :: .mark ';' :: _ =>
    if kw.raw "var" || kw.raw "void" then [.name ctx (kw.raw "var") name.text] else []
  | .word name :: .mark ':' :: .mark ';' :: _ => [.name ctx false name.text]
  | .word kw :: .mark '(' :: .mark ')' :: .mark ';' :: _ =>
    if kw.raw "super" then [.superCall superAllowed] else []
  | _ => ((loop ctx ts <|> declarationFacts ctx false ts) <|> tryCatch ctx ts).getD []

/-- No evidence about a cover grammar is reported before the closing
    parenthesis, any required arrow and the opening brace of the body. -/
private def parameters (ctx : Context) (kind : Definition) (superAllowed : Bool)
    (ts : Tokens) : Option Facts := do
  let .mark '(' :: xs := ts | none
  let (ps, tail) ← formals 8 xs
  let body ← match kind, tail with
    | .arrow, .arrow :: .mark '{' :: more => some more
    | .arrow, _ => none
    | _, .mark '{' :: more => some more
    | _, _ => none
  let (strict, rest) := directive body
  let localCtx := {ctx with alwaysStrict := ctx.alwaysStrict || strict}
  return ps.rules ++ [.params ctx.alwaysStrict kind strict ps.parameters] ++
    methodNames localCtx ps ++ bodyFacts localCtx superAllowed rest

private def modifier (name : String) : Tokens → Bool × Tokens
  | .word mod :: .mark '(' :: rest => (false, .word mod :: .mark '(' :: rest)
  | .word mod :: rest =>
    if mod.raw name then (true, rest) else (false, .word mod :: rest)
  | xs => (false, xs)

private def star : Tokens → Bool × Tokens
  | .mark '*' :: rest => (true, rest)
  | xs => (false, xs)

private def funHead (asyncFn : Bool) (ts : Tokens) : Option Facts := do
  let (gen, rest) := star ts
  let xs := match rest with
    | .word _ :: more => more
    | _ => rest
  parameters ⟨false, gen, asyncFn⟩ .function false xs

private def method (inClass derived : Bool) (ts : Tokens) : Option Facts := do
  let (isStatic, tail) := if inClass then modifier "static" ts else (false, ts)
  let (asyncFn, rest) := modifier "async" tail
  let (gen, afterStar) := star rest
  let (kind, names) :=
    if asyncFn || gen then (Definition.method, afterStar)
    else match modifier "get" afterStar with
      | (true, more) => (.getter, more)
      | _ => match modifier "set" afterStar with
        | (true, more) => (.setter, more)
        | _ => (.method, afterStar)
  let (privateName, facts, raw) ← match names with
    | .hash adjacent :: more => do
      guard inClass
      some (true, [Observation.privateId adjacent], more)
    | more => some (false, [], more)
  let .word name :: ps := raw | none
  let superAllowed := inClass && derived && !isStatic && !privateName && name.text == "constructor"
  let body ← parameters ⟨inClass, gen, asyncFn⟩ kind superAllowed ps
  return facts ++ body

private def classHead (ts : Tokens) : Option Facts := do
  let (classNames, tail) := match ts with
    | .word name :: rest =>
      if name.raw "extends" then ([], ts) else ([name.text], rest)
    | _ => ([], ts)
  let (derived, elems) ← match tail with
    | .mark '{' :: rest => some (false, rest)
    | .word ext :: .word base :: .mark '{' :: rest => do
      guard (ext.raw "extends" && !Names.reserved base.text)
      some (true, rest)
    | _ => none
  let inside ← match elems with
    | .mark '}' :: _ => some []
    | .word kw :: .mark '{' :: rest => do
      guard (kw.raw "static")
      some (bodyFacts ⟨true, false, true⟩ false rest)
    | _ => method true derived elems
  return bound ⟨true, false, false⟩ classNames ++ inside

/-- An ordinary function can have a simple repeated parameter in sloppy
    script code. Object and class methods always use UniqueFormalParameters. -/
private def head (expression : Bool) (ts : Tokens) : Option Facts :=
  match ts with
  | .word kw :: xs =>
    if kw.raw "class" then classHead xs
    else if kw.raw "function" then funHead false xs
    else if kw.raw "async" then
      match xs with
      | .word fn :: more => if fn.raw "function" then funHead true more else none
      | .mark '(' :: _ => parameters ⟨false, false, true⟩ .arrow false xs
      | _ => none
    else none
  | .mark '{' :: xs => if expression then method false false xs else none
  | .mark '(' :: _ => parameters {} .arrow false ts
  | _ => none

private def expression (ts : Tokens) : Option Facts :=
  match ts with
  | .mark '(' :: rest => head true ts <|> head true rest
  | _ => head true ts

private def statement (ts : Tokens) : Option Facts :=
  match ts with
  | .digit '0' :: .mark ',' :: rest => expression rest
  | .word kw :: .word x :: .mark '=' :: rest =>
    if (kw.raw "let" || kw.raw "const") && x.text == "let" then declarationFacts {} false ts
    else if declaration kw then expression rest else none
  | .word _ :: .mark '=' :: rest => expression rest
  | .mark '(' :: _ => expression ts
  | _ => head false ts <|> declarationFacts {} false ts <|> loop {} ts <|> tryCatch {} ts

/-- Only closed declarations with an explicit semicolon can precede the
    declaration or expression being examined. -/
private def preamble : Nat → Tokens → Tokens
  | 0, ts => ts
  | n + 1, .word kw :: .word x :: .mark '=' :: .digit '0' :: .mark ';' :: tail =>
    if kw.raw "var" then preamble n tail
    else .word kw :: .word x :: .mark '=' :: .digit '0' :: .mark ';' :: tail
  | n + 1, .word kw :: .word x :: .mark '=' :: .word y :: .mark ';' :: tail =>
    if kw.raw "var" && y.raw "false" then preamble n tail
    else .word kw :: .word x :: .mark '=' :: .word y :: .mark ';' :: tail
  | n + 1, .word kw :: .word x :: .mark ';' :: tail =>
    if kw.raw "var" then preamble n tail else .word kw :: .word x :: .mark ';' :: tail
  | _, ts => ts

structure Claim where
  facts : Facts
  suffix : List Char
  deriving Repr

def recognize (cs : List Char) : Option Claim := do
  let (ts, last) := window 40 cs
  let facts ← statement (preamble 2 ts)
  return ⟨facts, last.rest⟩

abbrev Reason := Observation

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def firstFailure (strict : Bool) : Facts → Option Reason
  | [] => none
  | q :: qs => if allowed strict q then firstFailure strict qs else some q

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  firstFailure strict claim.facts

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def Permitted (strict : Bool) (claim : Claim) : Prop :=
  ∀ q, q ∈ claim.facts → Allowed strict q

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem unread {body claim} (h : recognize body = some claim) :
    Suffix body claim.suffix := by
  unfold recognize at h
  cases read : window 40 body with
  | mk ts last =>
    rw [read] at h
    dsimp only at h
    cases obs : statement (preamble 2 ts) with
    | none => rw [obs] at h; cases h
    | some facts =>
      rw [obs] at h
      cases h
      exact last.suffix

theorem Isolated.exact_suffix {strict text claim} (h : Isolated strict text claim) :
    ∃ examined, bytes (effective strict text) = examined ++ claim.suffix := by
  obtain ⟨pre, body, all, _, bound⟩ := h
  obtain ⟨used, eq⟩ := (unread bound).witness
  exact ⟨pre ++ used, all.trans ((congrArg (pre ++ ·) eq).trans (List.append_assoc _ _ _).symm)⟩

theorem Permitted.sloppy {claim} (h : Permitted true claim) : Permitted false claim :=
  fun q found => (h q found).sloppy

theorem failure {strict facts reason} (h : firstFailure strict facts = some reason) :
    reason ∈ facts ∧ ¬ Allowed strict reason := by
  induction facts with
  | nil => cases h
  | cons q qs ih =>
    unfold firstFailure at h
    cases ok : allowed strict q with
    | true =>
      rw [ok] at h
      obtain ⟨mem, bad⟩ := ih h
      exact ⟨.tail q mem, bad⟩
    | false =>
      rw [ok] at h
      cases h
      refine ⟨.head _, ?_⟩
      intro yes
      rw [yes.checked] at ok
      cases ok

theorem explains {strict text why} (h : check strict text = some why) :
    ∃ claim, Isolated strict text claim ∧ why ∈ claim.facts ∧ ¬ Allowed strict why := by
  unfold check at h
  cases seen : inspect strict text with
  | none => rw [seen] at h; cases h
  | some claim =>
    rw [seen] at h
    exact ⟨claim, inspect_iff.mp seen, failure h⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨claim, iso, mem, bad⟩ := explains h
  exact ⟨claim, iso, fun ok => bad (ok reason mem)⟩

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t c, Script s t → Isolated s t c → Permitted s c) :
    ¬ Script strict text := by
  obtain ⟨claim, iso, bad⟩ := bad
  intro script
  exact bad (necessary strict text claim script iso)

theorem control {strict text claim} (seen : inspect strict text = some claim)
    (ok : Permitted strict claim) : ¬ SyntaxError strict text := by
  have recognized := inspect_iff.mp seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨claim, iso, bad⟩ := raw
  exact ⟨claim, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := rejects_sound h
  exact ⟨raw, raw.strict⟩


end JsProof.Test262.Negative.Bindings

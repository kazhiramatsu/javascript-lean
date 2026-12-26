import TestNegativeIterationHeads

/-!
Left-anchored Script observations for iteration heads, destructuring
assignments, catch parameters, variable lists and assignment to calls.
No expression is executed. A bounded lexical window retains the entire
unsupported suffix. Its end cannot stand for a delimiter.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.IterationErrors

open Bindings (Tokens Context)

private def functionBody (raw : Tokens) : Option (Context × Tokens) := do
  let ts := match raw with
    | .mark '(' :: tail => tail
    | _ => raw
  let .word kw :: rest := ts | none
  let asynchronous := kw.raw "async"
  let args ← if asynchronous then do
      let .word fn :: tail := rest | none
      guard (fn.raw "function")
      some tail
    else do
      guard (kw.raw "function")
      some rest
  let (generator, first) := match args with
    | .mark '*' :: more => (true, more)
    | _ => (false, args)
  let params := match first with
    | .word _ :: xs => xs
    | _ => first
  let .mark '(' :: .mark ')' :: .mark '{' :: body := params | none
  let (strict, tail) := match body with
    | .directive :: .mark ';' :: more => (true, more)
    | _ => (false, body)
  return (⟨strict, generator, asynchronous⟩, tail)

/-- A value-producing preamble can only be crossed as a complete declaration
    with a real terminator. No name in that preamble is assumed to be a
    particular test harness identifier. -/
private def iteratorValue : Tokens → Option Tokens
  | .word kw :: .word _ :: .mark '=' :: .mark '(' :: .word asyncWord :: .word fn ::
    .mark '*' :: .mark '(' :: .mark ')' :: .mark '{' :: .word verb :: .mark '*' ::
    .mark '[' :: .mark '[' :: rest => do
    guard (kw.raw "var" && asyncWord.raw "async" && fn.raw "function" && verb.raw "yield")
    let items := match rest with
      | .digit _ :: .mark ',' :: .digit _ :: .mark ',' :: .digit _ :: more => more
      | _ => rest
    let .mark ']' :: .mark ']' :: .mark ';' :: .mark '}' :: .mark ')' :: .mark '(' ::
      .mark ')' :: .mark ';' :: more := items | none
    return more
  | _ => none

private def objectValue : Tokens → Option Tokens
  | .word kw :: .word _ :: .mark '=' :: .mark '{' :: ts => do
    guard (kw.raw "const")
    let method := match ts with
      | .word mod :: tail => if mod.raw "async" then tail else ts
      | _ => ts
    let .mark '[' :: .word _ :: .mark '.' :: .word _ :: .mark ']' :: .mark '(' ::
      .mark ')' :: .mark '{' :: .mark '}' :: .mark '}' :: .mark ';' :: more := method | none
    return more
  | _ => none

private def core (ctx : Context) (ts : Tokens) : Option Facts :=
  loop ctx ts <|> assignment ctx ts <|> caught ctx ts <|> callTarget ts <|> singleStatement ts

private def inBody (ctx : Context) (ts : Tokens) : Option Facts := do
  let body := (objectValue ts).getD ts
  if let some (rules, tail) := variableList ctx body then
    return rules ++ (core ctx tail).getD []
  core ctx body

def statement (ts : Tokens) : Option Facts := do
  let (rules, first) := (variableList {} ts).getD ([], ts)
  let raw := (iteratorValue first <|> objectValue first).getD first
  let (ctx, body) := (functionBody raw).getD ({}, raw)
  let checks := (inBody ctx body).getD []
  guard (!rules.isEmpty || !checks.isEmpty)
  return rules ++ checks

structure Claim where
  facts : Facts
  suffix : List Char
  deriving Repr

def recognize (cs : List Char) : Option Claim := do
  let (ts, last) := window 6 cs
  let facts ← statement ts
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
  cases read : window 6 body with
  | mk ts last =>
    rw [read] at h
    dsimp only at h
    cases obs : statement ts with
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


end JsProof.Test262.Negative.IterationErrors

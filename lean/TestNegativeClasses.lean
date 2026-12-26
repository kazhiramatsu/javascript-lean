import TestNegativeClassRead

/-!
Script-level static errors in a bounded class grammar. A class-level check
requires a complete body. Later declarations can therefore discharge earlier
private references. Computed property names, lexical arrows and ordinary
functions are kept distinct. Every token after a closing brace is checked.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Classes

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def finish : Tokens → Option Tokens
  | .mark ';' :: tail => some tail
  | .mark '}' :: tail => some (.mark '}' :: tail)
  | _ => none

private def close (ts : Tokens) : Option Tokens := do
  let .mark '}' :: tail ← finish ts | none
  return tail

private def useMember (ts : Tokens) : Option (Notes × Tokens) := do
  let (_, notes, tail) ← member ts
  match tail with
  | .mark '(' :: .mark ')' :: more => some (notes, more)
  | more => some (notes, more)

private def nestedUse : Tokens → Option (Notes × Tokens)
  | .word kw _ :: .mark '(' :: .mark ')' :: .mark '{' :: xs
  | .word kw _ :: .word _ _ :: .mark '(' :: .mark ')' :: .mark '{' :: xs => do
    guard (kw.raw "function")
    let (notes, tail) ← useMember xs
    return (notes, ← close tail)
  | _ => none

private def atom : Tokens → Option Tokens
  | .digit :: .digit :: tail | .digit :: tail | .quoted _ :: tail => some tail
  | _ => none

private def fieldValue (ts : Tokens) : Option (Notes × Tokens) :=
  deleted ts <|> nestedUse ts <|> useMember ts <|>
    (do
      let (expr, rest) ← occurrence ts
      return (Notes.record (.initializer expr), rest)) <|>
    (do return ({}, ← atom ts))

private def field (ts : Tokens) : Option (Notes × Tokens) := do
  let (notes, tail) ← match ts with
    | .mark '=' :: rest => fieldValue rest
    | rest => some (Notes.mk [] [], rest)
  return (notes, ← finish tail)

/-- In this small shape the nested private binding ends before a following
    statement and cannot add a name to the surrounding class environment. -/
private def innerClass : Tokens → Option Tokens
  | .word kw _ :: .word _ _ :: .mark '{' :: .hash true :: .word _ _ :: xs
  | .word kw _ :: .word _ _ :: .word _ _ :: .word _ _ :: .mark '{' ::
      .hash true :: .word _ _ :: xs => do
    guard (kw.raw "class")
    let tail ← match xs with
      | .mark '=' :: after => atom after
      | _ => some xs
    close tail
  | _ => none

private def methodStatement (superAllowed : Bool) (ts : Tokens) : Option (Notes × Tokens) :=
  match ts with
  | .word kw _ :: .mark '(' :: .mark ')' :: more =>
    if kw.raw "super" then some (Notes.record (.superCall superAllowed), more)
    else useMember ts
  | .word kw _ :: .word w _ :: .mark ';' :: tail =>
    if kw.raw "return" && w.raw "this" then some ({}, .mark ';' :: tail)
    else none
  | .word kw _ :: xs =>
    if kw.raw "return" then useMember xs <|> (atom xs).map (fun tail => ({}, tail))
    else deleted ts <|> useMember ts
  | _ => useMember ts

private def methodBody (superAllowed : Bool) (ts : Tokens) : Option (Notes × Tokens) := do
  if let .mark '}' :: tail := ts then return ({}, tail)
  if let some (nested, .mark '}' :: tail) := nestedUse ts then return (nested, tail)
  let (earlier, main) : Notes × Tokens ← match ts with
    | .word kw _ :: .word _ _ :: .mark '=' :: xs => do
      guard (kw.raw "var")
      let (observations, .mark ';' :: code) ← useMember xs | none
      some (observations, code)
    | _ => some ({}, (innerClass ts).getD ts)
  let (notes, rest) ← methodStatement superAllowed main
  let next ← finish rest
  let .mark '}' :: last := (innerClass next).getD next | none
  return (earlier.merge notes, last)

private def arguments (superAllowed : Bool) : Tokens → Option (Notes × Tokens)
  | .mark '(' :: .mark ')' :: .mark '{' :: rest
  | .mark '(' :: .word _ _ :: .mark ')' :: .mark '{' :: rest => some ({}, rest)
  | .mark '(' :: .word _ _ :: .mark '=' :: .word kw _ :: .mark '(' :: .mark ')' ::
      .mark ')' :: .mark '{' :: rest => do
    guard (kw.raw "super")
    return (Notes.record (.superCall superAllowed), rest)
  | _ => none

private def method (derived : Bool) (x : Element) (ts : Tokens) : Option (Notes × Tokens) := do
  let allowedSuper := derived && x.constructor
  let (params, xs) ← arguments allowedSuper ts
  let (body, rest) ← methodBody allowedSuper xs
  return (params.merge body, rest)

private def modifierHead : Tokens → Bool
  | .word _ _ :: _ | .quoted _ :: _ | .hash _ :: _
  | .mark '*' :: _ | .mark '[' :: _ | .badStart _ :: _ => true
  | _ => false

private def modifier (name : String) (ts : Tokens) : Bool × Tokens :=
  match ts with
  | .word kw _ :: rest =>
    if kw.raw name && modifierHead rest then (true, rest) else (false, ts)
  | _ => (false, ts)

private def dispatch (ts : Tokens) : Option Role × Tokens :=
  match modifier "async" ts with
  | (true, .mark '*' :: xs) => (some .special, xs)
  | (true, xs) => (some .special, xs)
  | (false, .mark '*' :: xs) => (some .special, xs)
  | _ => match modifier "get" ts with
    | (true, xs) => (some .getter, xs)
    | _ => match modifier "set" ts with
      | (true, xs) => (some .setter, xs)
      | _ => (none, ts)

/-- Two unseparated element names with no possible modifier cannot become
    two class fields by ASI. A line break disables this observation. -/
private def adjacent (ts : Tokens) : Bool :=
  match ts with
  | .word w true :: .word _ _ :: _
  | .word w true :: .mark '*' :: _
  | .word w true :: .hash _ :: _ =>
    -- Leave a possible auto-accessor modifier to the decorators grammar.
    -- An escape cannot spell a contextual terminal.
    !(w.raw "async" || w.raw "get" || w.raw "set" || w.raw "static" || w.raw "accessor")
  | .hash _ :: .word _ true :: .hash _ :: _ => true
  | _ => false

private def entry (derived : Bool) (ts : Tokens) : Option (Component × Tokens) := do
  let (isStatic, rest) := modifier "static" ts
  let (kind, names) := dispatch rest
  let (fieldName, keyNotes, tail) ← key names
  let role := kind.getD (match tail with | .mark '(' :: _ => .plain | _ => .field)
  let descriptor := Element.mk fieldName role isStatic
  let (notes, left) ← match role with
    | .field =>
      if adjacent names then some (Notes.record (.fieldBoundary false), tail)
      else field tail
    | _ => method derived descriptor tail
  return (⟨descriptor, keyNotes.merge notes⟩, left)

def classBody (derived : Bool) : Nat → Tokens → Option (List Component × Tokens)
  | _, .mark '}' :: rest => some ([], rest)
  | 0, _ => none
  | n + 1, .mark ';' :: rest => classBody derived n rest
  | n + 1, ts => do
    let (item, more) ← entry derived ts
    let (items, tail) ← classBody derived n more
    return (item :: items, tail)

private def classStart : Tokens → Option Tokens
  | .word decl _ :: .word _ _ :: .mark '=' :: .word kw _ :: tail => do
    guard (decl.raw "var" && kw.raw "class")
    return tail
  | .digit :: .mark ',' :: .word kw _ :: tail
  | .word kw _ :: tail => do
    guard (kw.raw "class")
    return tail
  | _ => none

def classDecl (ts : Tokens) : Option (List Component × Tokens) := do
  let tail ← classStart ts
  let xs := match tail with
    | .word w _ :: next => if w.raw "extends" then tail else next
    | _ => tail
  let (derived, body) ← match xs with
    | .mark '{' :: rest => some (false, rest)
    | .word ext _ :: .word base _ :: .mark '{' :: rest => do
      guard (ext.raw "extends" && !Names.reserved base.text)
      some (true, rest)
    | _ => none
  classBody derived 10 body

private def skipSemi : Tokens → Tokens
  | .mark ';' :: xs => xs
  | xs => xs

private def preamble : Tokens → Tokens
  | .word kw line :: .word x xline :: .mark '=' :: .quoted val :: .mark ';' :: tail =>
    if kw.raw "var" then tail
    else .word kw line :: .word x xline :: .mark '=' :: .quoted val :: .mark ';' :: tail
  | tokens => tokens

structure Claim where
  components : List Component
  outside : Facts := []
  deriving Repr

def Claim.facts (c : Claim) : Facts := requirements c.components ++ c.outside

/-- If two source-level classes occur in sequence, observations for the
    first class are evaluated in their own environment. A superclass private
    binding is never transferred into the second class's environment. -/
def script (ts : Tokens) : Option Claim := do
  let (components, raw) ← classDecl (preamble ts)
  let rest := skipSemi raw
  if rest.isEmpty then return ⟨components, []⟩
  if let .word kw _ :: tail := rest then
    if kw.raw "new" then
      let (outside, last) ← useMember tail
      guard (skipSemi last).isEmpty
      return ⟨components, outside.obligations []⟩
  let (other, finalTokens) ← classDecl rest
  guard (skipSemi finalTokens).isEmpty
  return ⟨other, requirements components⟩

def recognize (cs : List Char) : Option Claim := do
  let ts ← scan 100 cs
  script ts

theorem recognized {cs claim} (h : recognize cs = some claim) :
    ∃ ts, Scanned cs ts ∧ script ts = some claim := by
  unfold recognize at h
  cases line : scan 100 cs with
  | none => rw [line] at h; cases h
  | some ts =>
    rw [line] at h
    exact ⟨ts, scan_sound line, h⟩

abbrev Reason := Observation

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def firstFailure : Facts → Option Reason
  | [] => none
  | q :: qs => if allowed q then firstFailure qs else some q

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  firstFailure claim.facts

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def Permitted (_strict : Bool) (claim : Claim) : Prop :=
  ∀ q, q ∈ claim.facts → Allowed q

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem Permitted.sloppy {claim} (h : Permitted true claim) : Permitted false claim := h

theorem Permitted.allPairs {strict claim} (h : Permitted strict claim) :
    (claim.components.map Component.descriptor).Pairwise Compatible :=
  declarations fun q member => h q (List.mem_append_left _ member)

theorem Permitted.allDeclared {strict claim c w} (h : Permitted strict claim)
    (member : c ∈ claim.components) (read : w ∈ c.notes.needs) : w ∈ privateNames claim.components :=
  resolution (fun q mem => h q (List.mem_append_left _ mem)) member read

theorem failure {facts reason} (h : firstFailure facts = some reason) :
    reason ∈ facts ∧ ¬ Allowed reason := by
  induction facts with
  | nil => cases h
  | cons q qs ih =>
    unfold firstFailure at h
    cases ok : allowed q with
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
    ∃ claim, Isolated strict text claim ∧ why ∈ claim.facts ∧ ¬ Allowed why := by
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


end JsProof.Test262.Negative.Classes

import TestNegativeLex

/-!
A sufficient local violation for ECMAScript 2025 Script syntax.
The fragment requires an isolated expression statement, optionally after
a directive supplied by the harness, the Test262 sentinel, and an empty
function declaration. No unsupported lexical or syntactic form can itself
serve as a witness of invalid JavaScript.
-/

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative

local instance (priority := high) : BEq String := ⟨fun x y => decide (x = y)⟩

private def notSpace : Token → Bool
  | .space => false
  | _ => true

private def barrier : Token → Bool
  | .barrier => true
  | _ => false

private def identifier (s : String) : Bool :=
  !["await", "break", "case", "catch", "class", "const", "continue", "debugger",
    "default", "do", "else", "enum", "export", "extends", "finally", "for",
    "function", "if", "implements", "import", "in", "instanceof", "interface",
    "let", "new", "package", "private", "protected", "public", "return",
    "static", "super", "switch", "this", "throw", "try", "var", "while", "with",
    "yield"].any (fun reserved => s == reserved)

private def restricted (s : String) := s == "eval" || s == "arguments"

private def directive (strict : Bool) (ts : List Token) : Option (List Token) :=
  if strict then
    match ts with
    | .directive :: .semi :: .barrier :: rest => some rest
    | _ => none
  else some ts

private def sentinel (ts : List Token) : List Token :=
  match ts with
  | .word s :: .lp :: .rp :: .semi :: rest =>
    if s == "$DONOTEVALUATE" then rest.dropWhile barrier else ts
  | _ => ts

private def declaration (ts : List Token) : List Token :=
  match ts with
  | .word f :: .word name :: .lp :: .rp :: .lc :: .rc :: rest =>
    if f == "function" && identifier name && !restricted name
    then rest.dropWhile barrier else ts
  | _ => ts

/-- All consumed prefixes end at unambiguous statement boundaries.
    Only whitespace and complete comments may follow the final semicolon.
    No grammar below accepts a barrier token inside the statement. -/
def isolate (strict : Bool) (ts : List Token) : Option (List Token) := do
  let rest ← directive strict (ts.filter notSpace)
  let stmt := declaration (sentinel (rest.dropWhile barrier))
  let .semi :: rev ← some (stmt.reverse.dropWhile barrier) | none
  return rev.reverse

/-- A parenthesized binary subexpression contributes no top-level operator. -/
inductive Chain : List Token → List Op → Prop where
  | atom : Chain [.literal] []
  | grouped : Chain [.lp, .literal, .logical inner, .literal, .rp] []
  | next : Chain ts ops → Chain (.literal :: .logical op :: ts) (op :: ops)
  | groupedNext : Chain ts ops →
      Chain (.lp :: .literal :: .logical inner :: .literal :: .rp :: .logical op :: ts)
        (op :: ops)

structure Projection (ts : List Token) where
  ops : List Op
  spelling : Chain ts ops

def project : (ts : List Token) → Option (Projection ts)
  | [.literal] => some ⟨[], .atom⟩
  | [.lp, .literal, .logical _, .literal, .rp] => some ⟨[], .grouped⟩
  | .literal :: .logical op :: ts =>
    (project ts).map fun p => ⟨op :: p.ops, .next p.spelling⟩
  | .lp :: .literal :: .logical _ :: .literal :: .rp :: .logical op :: ts =>
    (project ts).map fun p => ⟨op :: p.ops, .groupedNext p.spelling⟩
  | _ => none

def nameTarget (s : String) : AssignmentTarget :=
  if restricted s then .restricted else .identifier

/-- Exact spelling of each certified statement, including its full LHS. -/
inductive Spelling : List Token → Shape → Prop where
  | chain : Chain ts ops → Spelling ts (.chain ops)
  | prefixLiteral : Spelling [.unary, .literal, .power, .literal] (.power .unary)
  | prefixMember : identifier obj = true →
      Spelling [.unary, .word obj, .dot, .word key, .power, .literal] (.power .unary)
  | power : Spelling [.literal, .power, .literal] (.power .update)
  | prefixRight : Spelling [.literal, .power, .unary, .literal] (.power .update)
  | groupedLeft : Spelling [.lp, .unary, .literal, .rp, .power, .literal] (.power .update)
  | literal : Spelling [.literal, .assign op, .literal] (.logicalAssignment .literal)
  | call : identifier f = true →
      Spelling [.word f, .lp, .rp, .assign op, .literal] (.logicalAssignment .call)
  | name : identifier s = true →
      Spelling [.word s, .assign op, .literal] (.logicalAssignment (nameTarget s))
  | member : identifier obj = true →
      Spelling [.word obj, .dot, .word key, .assign op, .literal] (.logicalAssignment .member)

structure View (ts : List Token) where
  shape : Shape
  spelling : Spelling ts shape

def recognize : (ts : List Token) → Option (View ts)
  | [.unary, .literal, .power, .literal] => some ⟨_, .prefixLiteral⟩
  | [.unary, .word obj, .dot, .word _, .power, .literal] =>
    if h : identifier obj then some ⟨_, .prefixMember h⟩ else none
  | [.literal, .power, .literal] => some ⟨_, .power⟩
  | [.literal, .power, .unary, .literal] => some ⟨_, .prefixRight⟩
  | [.lp, .unary, .literal, .rp, .power, .literal] => some ⟨_, .groupedLeft⟩
  | [.literal, .assign _, .literal] => some ⟨_, .literal⟩
  | [.word f, .lp, .rp, .assign _, .literal] =>
    if h : identifier f then some ⟨_, .call h⟩ else none
  | [.word s, .assign _, .literal] =>
    if h : identifier s then some ⟨_, .name h⟩ else none
  | [.word obj, .dot, .word _, .assign _, .literal] =>
    if h : identifier obj then some ⟨_, .member h⟩ else none
  | ts => (project ts).map fun p => ⟨_, .chain p.spelling⟩

def inspect (strict : Bool) (text : String) : Option Shape := do
  let ts ← lexAll (effective strict text)
  let body ← isolate strict ts
  return (← recognize body).shape

def check (strict : Bool) (text : String) : Option Reason :=
  (inspect strict text).bind (violation strict)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

/-- The whole variant is lexed. The statement has a positive spelling
    derivation independent of how the expression recognizer is run. -/
def Isolated (strict : Bool) (text : String) (shape : Shape) : Prop :=
  let data := bytes (effective strict text)
  ascii data = true ∧ ∃ ts body, Lexed data ts ∧ isolate strict ts = some body ∧
    Spelling body shape

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ shape, Isolated strict text shape ∧ ¬ Permitted strict shape

theorem inspect_sound {strict text shape} (h : inspect strict text = some shape) :
    Isolated strict text shape := by
  unfold inspect at h
  cases lex : lexAll (effective strict text) with
  | none => rw [lex] at h; cases h
  | some ts =>
    rw [lex] at h
    change (isolate strict ts).bind (fun body =>
      (recognize body).bind (fun view => some view.shape)) = some shape at h
    cases iso : isolate strict ts with
    | none => rw [iso] at h; cases h
    | some body =>
      rw [iso] at h
      change (recognize body).bind (fun view => some view.shape) = some shape at h
      cases seen : recognize body with
      | none => rw [seen] at h; cases h
      | some view =>
        rw [seen] at h
        cases h
        obtain ⟨ascii, tokens⟩ := lexAll_sound lex
        exact ⟨ascii, ts, body, tokens, iso, view.spelling⟩

theorem explains {strict text reason} (h : check strict text = some reason) :
    ∃ shape, Isolated strict text shape ∧ violation strict shape = some reason := by
  unfold check at h
  cases parsed : inspect strict text with
  | none => rw [parsed] at h; cases h
  | some shape =>
    rw [parsed] at h
    exact ⟨shape, inspect_sound parsed, h⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨shape, isolated, invalid⟩ := explains h
  exact ⟨shape, isolated, violation_sound invalid⟩

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

/-- A link for any larger Script semantics with these necessary conditions. -/
theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t sh, Script s t → Isolated s t sh → Permitted s sh) :
    ¬ Script strict text := by
  obtain ⟨shape, isolated, violation⟩ := bad
  intro script
  exact violation (necessary strict text shape script isolated)

end JsProof.Test262.Negative

import TestNegativeLex

/-!
Additional Script tokens for a closed set of assignment and update targets.
The base scanner remains responsible for comments, line terminators, words,
integer tokens and the exact strict-mode directive. Barriers are preserved.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Targets

local instance (priority := high) : BEq Char := ⟨fun x y => decide (x = y)⟩
local instance (priority := high) : BEq String := ⟨fun x y => decide (x = y)⟩

inductive Atom where
  | name | restricted | literal | thisValue
  deriving Repr

inductive Assign where
  | ordinary | compound | logical
  deriving Repr

inductive T where
  | atom (a : Atom)
  | assign (op : Assign)
  | unary | sign | update | binary | star
  | dot | optional | lp | rp | lc | rc | semi
  | question | colon | comma | arrow
  | construct | fn | asyncKw | classKw | constKw
  | sentinel | directive | space | barrier
  deriving Repr

private def classifyWord (s : String) : Option T :=
  if s == "$DONOTEVALUATE" then some .sentinel
  else if s == "this" then some (.atom .thisValue)
  else if s == "arguments" || s == "eval" then some (.atom .restricted)
  else if s == "instanceof" || s == "in" then some .binary
  else if s == "new" then some .construct
  else if s == "function" then some .fn
  else if s == "async" then some .asyncKw
  else if s == "class" then some .classKw
  else if s == "const" then some .constKw
  else if ["await", "break", "case", "catch", "continue", "debugger", "default",
      "do", "else", "enum", "export", "extends", "finally", "for", "if",
      "implements", "import", "interface", "let", "package", "private", "protected",
      "public", "return", "static", "super", "switch", "throw", "try", "var",
      "while", "with", "yield"].any (fun w => s == w)
    then none
  else some (.atom .name)

private def ofBase : Token → Option T
  | .word s => classifyWord s
  | .literal => some (.atom .literal)
  | .logical _ | .power => some .binary
  | .assign _ => some (.assign .logical)
  | .unary => some .unary
  | .lp => some .lp
  | .rp => some .rp
  | .lc => some .lc
  | .rc => some .rc
  | .dot => some .dot
  | .semi => some .semi
  | .directive => some .directive
  | .space => some .space
  | .barrier => some .barrier

abbrev Piece (cs : List Char) := Option (T × Tail cs)

private def base (c : Char) (cs : List Char) : Piece cs := do
  let (tok, tail) ← lexOne c cs
  return (← ofBase tok, tail)

private def one (t : T) (cs : List Char) : Piece cs := some (t, here cs)

private def more (c : Char) (r : Piece cs) : Piece (c :: cs) :=
  r.map fun (tok, tail) => (tok, skip c tail)

private def arithmetic (normal : T) : (cs : List Char) → Piece cs
  | '=' :: rest => more '=' (one (.assign .compound) rest)
  | cs => one normal cs

private def equals (ordinary : T) : (cs : List Char) → Piece cs
  | '=' :: '=' :: rest => more '=' (more '=' (one .binary rest))
  | '=' :: rest => more '=' (one .binary rest)
  | cs => one ordinary cs

/-- Distinguish *= from **=, = from => and equality, and single-character
    operators from logical ones. Unknown HTML comment syntax is excluded. -/
def token (c : Char) (cs : List Char) : Piece cs :=
  match c, cs with
  | '<', '!' :: '-' :: '-' :: _ | '-', '-' :: '>' :: _ => none
  | '+', '+' :: rest => more '+' (one .update rest)
  | '-', '-' :: rest => more '-' (one .update rest)
  | '+', rest | '-', rest => arithmetic .sign rest
  | '/', '/' :: rest => base '/' ('/' :: rest)
  | '/', '*' :: rest => base '/' ('*' :: rest)
  | '&', '&' :: rest => base '&' ('&' :: rest)
  | '|', '|' :: rest => base '|' ('|' :: rest)
  | '?', '?' :: rest => base '?' ('?' :: rest)
  | '/', rest | '%', rest | '^', rest | '&', rest | '|', rest => arithmetic .binary rest
  | '*', '*' :: rest => more '*' (arithmetic .binary rest)
  | '*', rest => arithmetic .star rest
  | '>', '>' :: '>' :: rest => more '>' (more '>' (arithmetic .binary rest))
  | '>', '>' :: rest => more '>' (arithmetic .binary rest)
  | '<', '<' :: rest => more '<' (arithmetic .binary rest)
  | '>', '=' :: rest | '<', '=' :: rest => more '=' (one .binary rest)
  | '>', rest | '<', rest => one .binary rest
  | '=', '>' :: rest => more '>' (one .arrow rest)
  | '=', rest => equals (.assign .ordinary) rest
  | '!', rest => equals .unary rest
  | '?', '.' :: rest =>
    if rest.head?.any (fun x => '0' ≤ x && x ≤ '9') then none
    else more '.' (one .optional rest)
  | '?', rest => one .question rest
  | ':', rest => one .colon rest
  | ',', rest => one .comma rest
  | '\'', '\'' :: rest => more '\'' (one (.atom .literal) rest)
  | '\'', 'x' :: '\'' :: rest => more 'x' (more '\'' (one (.atom .literal) rest))
  | ch, rest => base ch rest

def scan : Nat → List Char → Option (List T)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: cs =>
    match token c cs with
    | none => none
    | some (k, tail) => (scan fuel tail.rest).map (k :: ·)

def lex (s : String) : Option (List T) :=
  if ascii (bytes s) then scan s.utf8ByteSize (bytes s) else none

inductive Scanned : List Char → List T → Prop where
  | done : Scanned [] []
  | emit : token c cs = some (k, tail) → Scanned tail.rest ts →
      Scanned (c :: cs) (k :: ts)

theorem scan_sound {fuel cs ts} (h : scan fuel cs = some ts) : Scanned cs ts := by
  induction fuel generalizing cs ts with
  | zero =>
    cases cs with
    | nil => cases h; exact .done
    | cons => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : token c cs with
      | none => rw [scan, step] at h; cases h
      | some pair =>
        obtain ⟨k, tail⟩ := pair
        rw [scan, step] at h
        change (scan n tail.rest).map (k :: ·) = some ts at h
        cases next : scan n tail.rest with
        | none => rw [next] at h; cases h
        | some rest =>
          rw [next] at h
          cases h
          exact .emit step (ih next)

theorem lex_sound {s ts} (h : lex s = some ts) :
    ascii (bytes s) = true ∧ Scanned (bytes s) ts := by
  unfold lex at h
  split at h
  · exact ⟨by assumption, scan_sound h⟩
  · cases h

theorem Scanned.covered {cs ts} (h : Scanned cs ts) :
    ∃ chunks : List (List Char), chunks.flatten = cs ∧ chunks.length = ts.length ∧
      chunks.all (fun chunk => !chunk.isEmpty) = true := by
  induction h with
  | done => exact ⟨[], rfl, rfl, rfl⟩
  | @emit c cs k tail ts _ _ ih =>
    obtain ⟨chunk, eq⟩ := tail.suffix.witness
    obtain ⟨chunks, flat, size, all⟩ := ih
    refine ⟨(c :: chunk) :: chunks, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, flat]; exact congrArg (List.cons c) eq.symm
    · exact congrArg Nat.succ size
    · exact all

end JsProof.Test262.Negative.Targets

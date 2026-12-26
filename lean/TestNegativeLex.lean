import TestNegativeGrammar

/-!
A conservative scanner of raw script bytes for local grammar violations.
Everything outside the recognized ASCII fragment yields no evidence. Only
complete comments and the exact double-quoted strict directive are accepted.
Every successful scan ends in the empty-input rule of Lexed.
-/

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative

local instance (priority := high) : BEq Char := ⟨fun x y => decide (x = y)⟩
local instance (priority := high) : BEq String := ⟨fun x y => decide (x = y)⟩

def effective (strict : Bool) (text : String) : String :=
  if strict then "\"use strict\";\n" ++ text else text

def bytes (s : String) : List Char :=
  s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)

def ascii (cs : List Char) := cs.all fun c => c.toNat < 128

/-- Scanner primitives may only drop a prefix. -/
inductive Suffix : List Char → List Char → Prop where
  | same : Suffix cs cs
  | skip : Suffix cs rest → Suffix (c :: cs) rest

theorem Suffix.witness {cs rest} (h : Suffix cs rest) : ∃ raw, cs = raw ++ rest := by
  induction h with
  | same => exact ⟨[], rfl⟩
  | @skip _ _ c _ ih =>
    obtain ⟨raw, eq⟩ := ih
    exact ⟨c :: raw, congrArg (List.cons c) eq⟩

structure Tail (cs : List Char) where
  rest : List Char
  suffix : Suffix cs rest

def here (cs : List Char) : Tail cs := ⟨cs, .same⟩
def skip (c : Char) (r : Tail cs) : Tail (c :: cs) := ⟨r.rest, .skip r.suffix⟩

private def exactPrefix : List Char → (cs : List Char) → Option (Tail cs)
  | [], cs => some (here cs)
  | _ :: _, [] => none
  | p :: ps, c :: cs =>
    if p == c then (exactPrefix ps cs).map (skip c) else none

private def isLine (c : Char) : Bool := c == '\n' || c == '\r'

private def lineEnd : (cs : List Char) → Tail cs
  | [] => here []
  | c :: cs => if isLine c then here (c :: cs) else skip c (lineEnd cs)

/-- The star in the opening delimiter cannot close the comment. -/
private def blockEnd : (cs : List Char) → Option (Tail cs)
  | [] => none
  | '*' :: '/' :: rest => some (skip '*' (skip '/' (here rest)))
  | c :: cs => (blockEnd cs).map (skip c)

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def start (c : Char) : Bool :=
  c == '_' || c == '$' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
private def part (c : Char) := start c || digit c

private def span (p : Char → Bool) : (cs : List Char) → List Char × Tail cs
  | [] => ([], here [])
  | c :: cs =>
    if p c then
      let (taken, tail) := span p cs
      (c :: taken, skip c tail)
    else ([], here (c :: cs))

inductive Token where
  | word (name : String)
  | literal
  | logical (op : Op)
  | assign (op : Op)
  | unary | power
  | lp | rp | lc | rc | dot | semi
  | directive | space | barrier
  deriving Repr

private def word (s : String) : Token :=
  if s == "true" || s == "false" || s == "null" then .literal
  else if s == "typeof" || s == "void" || s == "delete" then .unary
  else .word s

private def symbol (c : Char) (cs : List Char) : Option (Token × Tail cs) :=
  match c, cs with
  | '/', '/' :: rest => some (.barrier, skip '/' (lineEnd rest))
  | '/', '*' :: rest => (blockEnd rest).map fun r => (.barrier, skip '*' r)
  | '"', rest => (exactPrefix (bytes "use strict\"") rest).map fun r => (.directive, r)
  | '&', '&' :: '=' :: rest => some (.assign .andOp, skip '&' (skip '=' (here rest)))
  | '|', '|' :: '=' :: rest => some (.assign .orOp, skip '|' (skip '=' (here rest)))
  | '?', '?' :: '=' :: rest => some (.assign .nullish, skip '?' (skip '=' (here rest)))
  | '&', '&' :: rest => some (.logical .andOp, skip '&' (here rest))
  | '|', '|' :: rest => some (.logical .orOp, skip '|' (here rest))
  | '?', '?' :: rest => some (.logical .nullish, skip '?' (here rest))
  | '*', '*' :: '=' :: _ | '+', '+' :: _ | '-', '-' :: _ | '!', '=' :: _ => none
  | '*', '*' :: rest => some (.power, skip '*' (here rest))
  | '+', rest | '-', rest | '!', rest | '~', rest => some (.unary, here rest)
  | '(', rest => some (.lp, here rest)
  | ')', rest => some (.rp, here rest)
  | '{', rest => some (.lc, here rest)
  | '}', rest => some (.rc, here rest)
  | '.', rest => some (.dot, here rest)
  | ';', rest => some (.semi, here rest)
  | _, _ => none

/-- Comments are barriers, even when they might contain no line terminator.
    This prevents certification across a possible ASI boundary. -/
def lexOne (c : Char) (cs : List Char) : Option (Token × Tail cs) :=
  if isLine c then some (.barrier, here cs)
  else if c == ' ' || c == '\t' || c.toNat == 11 || c.toNat == 12 then
    some (.space, here cs)
  else if start c then
    let (taken, rest) := span part cs
    some (word (String.ofList (c :: taken)), rest)
  else if digit c then
    let (taken, tail) := span digit cs
    if (c == '0' && !taken.isEmpty) || tail.rest.head?.any (fun x => part x || x == '.') then
      none
    else some (.literal, tail)
  else symbol c cs

def scan : Nat → List Char → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: cs =>
    match lexOne c cs with
    | none => none
    | some (k, tail) => (scan fuel tail.rest).map (k :: ·)

def lexAll (s : String) : Option (List Token) :=
  let data := bytes s
  if ascii data then scan s.utf8ByteSize data else none

inductive Lexed : List Char → List Token → Prop where
  | done : Lexed [] []
  | emit : lexOne c cs = some (k, tail) → Lexed tail.rest ts →
      Lexed (c :: cs) (k :: ts)

theorem scan_sound {fuel cs ts} (h : scan fuel cs = some ts) : Lexed cs ts := by
  induction fuel generalizing cs ts with
  | zero =>
    cases cs with
    | nil => cases h; exact .done
    | cons => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : lexOne c cs with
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

theorem lexAll_sound {s ts} (h : lexAll s = some ts) :
    ascii (bytes s) = true ∧ Lexed (bytes s) ts := by
  change (if ascii (bytes s) then scan s.utf8ByteSize (bytes s) else none) = some ts at h
  split at h
  · exact ⟨by assumption, scan_sound h⟩
  · cases h

theorem Lexed.deterministic {cs ts us} (h : Lexed cs ts) (other : Lexed cs us) : ts = us := by
  induction h generalizing us with
  | done => cases other; rfl
  | emit step _ ih =>
    cases other with
    | emit alt next =>
      rw [step] at alt
      cases alt
      exact congrArg (List.cons _) (ih next)

/-- There is one nonempty raw chunk per token, and no trailing bytes. -/
theorem Lexed.covered {cs ts} (h : Lexed cs ts) :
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

end JsProof.Test262.Negative

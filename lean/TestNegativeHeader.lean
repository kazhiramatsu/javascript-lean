import TestNegativeLex

/-!
Script framing for local string, template and RegExp violations.
Raw UTF-8 comments are allowed. A line comment ends before CR, LF, LS or PS.
Only exact harness calls ending in a semicolon can precede the isolated body.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Header

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

private theorem follow {xs ys zs} (a : Suffix xs ys) (b : Suffix ys zs) : Suffix xs zs := by
  induction a with
  | same => exact b
  | skip _ ih => exact .skip (ih b)

private def thenTail (a : Tail xs) (b : Tail a.rest) : Tail xs :=
  ⟨b.rest, follow a.suffix b.suffix⟩

def consume : List Char → (cs : List Char) → Option (Tail cs)
  | [], cs => some (here cs)
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then (consume ps cs).map (skip c) else none

def takeText (word : String) (cs : List Char) : Option (List Char) :=
  (consume (bytes word) cs).map (·.rest)

def separator (c : Char) (cs : List Char) : Bool :=
  c == '\n' || c == '\r' ||
    (c.toNat == 226 && match cs with
      | a :: b :: _ => a.toNat == 128 && (b.toNat == 168 || b.toNat == 169)
      | _ => false)

private def lineEnd : (cs : List Char) → Tail cs
  | [] => here []
  | c :: cs => if separator c cs then here (c :: cs) else skip c (lineEnd cs)

private def blank (c : Char) :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12

private def step (c : Char) (cs : List Char) : Option (Tail cs) :=
  match c, cs with
  | '/', '/' :: rest => some (skip '/' (lineEnd rest))
  | '/', '*' :: rest => do
    let (.barrier, tail) ← lexOne '/' ('*' :: rest) | none
    return tail
  | ch, rest => if blank ch then some (here rest) else none

/-- The budget can only leave unconsumed bytes. In particular, an unfinished
    block comment can never cause any following input to be discarded. -/
def trivia : Nat → (cs : List Char) → Tail cs
  | 0, cs => here cs
  | _ + 1, [] => here []
  | n + 1, c :: cs =>
    match step c cs with
    | none => here (c :: cs)
    | some first => skip c (thenTail first (trivia n first.rest))

def trim (cs : List Char) := (trivia 128 cs).rest

def ends (cs : List Char) : Bool :=
  match trim cs with
  | [] => true
  | ';' :: rest => (trim rest).isEmpty
  | _ => false

private def afterComments (cs : List Char) : Tail cs :=
  let first := trivia 128 cs
  match consume (bytes "$DONOTEVALUATE();") first.rest with
  | none => first
  | some call => thenTail first (thenTail call (trivia 128 call.rest))

def source (strict : Bool) (text : String) : Option (List Char) := do
  let data := bytes (effective strict text)
  let original ← if strict then consume (bytes "\"use strict\";\n") data else some (here data)
  return (afterComments original.rest).rest

theorem source_strict (text : String) : source true text = source false text := by rfl

theorem source_suffix {strict text body} (h : source strict text = some body) :
    Suffix (bytes (effective strict text)) body := by
  have raw : Suffix (bytes text) body := by
    cases strict
    · cases h
      exact (afterComments (bytes text)).suffix
    · rw [source_strict] at h
      cases h
      exact (afterComments (bytes text)).suffix
  cases strict with
  | false => exact raw
  | true =>
    have append : ∀ pre : List Char, Suffix (pre ++ bytes text) body := by
      intro pre
      induction pre with
      | nil => exact raw
      | cons _ _ ih => exact .skip ih
    exact append (bytes "\"use strict\";\n")

def inspect (parse : List Char → Option α) (strict : Bool) (text : String) : Option α :=
  (source strict text).bind parse

def Isolated (parse : List Char → Option α) (strict : Bool) (text : String) (claim : α) : Prop :=
  ∃ pre body, bytes (effective strict text) = pre ++ body ∧
    source strict text = some body ∧ parse body = some claim

theorem inspect_iff {parse : List Char → Option α} {strict text claim} :
    inspect parse strict text = some claim ↔ Isolated parse strict text claim := by
  unfold inspect
  constructor
  · intro h
    cases read : source strict text with
    | none => rw [read] at h; cases h
    | some body =>
      rw [read] at h
      obtain ⟨pre, eq⟩ := (source_suffix read).witness
      exact ⟨pre, body, eq, read, h⟩
  · rintro ⟨_, _, _, read, parsed⟩
    rw [read]
    exact parsed

theorem Isolated.strict {parse : List Char → Option α} {text claim}
    (h : Isolated parse false text claim) : Isolated parse true text claim := by
  apply inspect_iff.mp
  unfold inspect
  rw [source_strict]
  exact inspect_iff.mpr h

theorem Isolated.unique {parse : List Char → Option α} {strict text left right}
    (a : Isolated parse strict text left) (b : Isolated parse strict text right) :
    left = right := Option.some.inj ((inspect_iff.mpr a).symm.trans (inspect_iff.mpr b))

end JsProof.Test262.Negative.Header

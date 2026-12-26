import TestNegativeBindingRead
import TestNegativeClassGrammar

/-!
A closed scanner for small class bodies. It shares the binding reader's
identifier and keyword handling. Unsupported escapes, token kinds and trailing
bytes cannot count as evidence of a syntax error.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Classes

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

inductive Token where
  | word (w : Names.Spelled) (sameLine : Bool)
  | quoted (text : String)
  | mark (c : Char)
  | hash (adjacent : Bool)
  | badStart (n : Nat)
  | digit | arrow | equality | optional
  deriving Repr

abbrev Tokens := List Token

/-- Restricted to simple quoted property names and literal values. Escaped
    names inside strings are outside this fragment. -/
private def quoted (q : Char) (ts : List Char) : Option (Token × List Char) := do
  let c :: cs := ts | none
  let (w, rest) ← Names.readName c cs
  guard (!w.escaped)
  let endQ :: tail := rest.rest | none
  guard (endQ == q)
  return (.quoted w.text, tail)

private def continuous : List Char → Bool
  | [] => true
  | c :: cs =>
    if c == ' ' || c == '\t' || c.toNat == 11 || c.toNat == 12 then continuous cs
    else c != '/' && !Header.separator c cs

private def common (ts : List Char) : Option (Token × List Char) := do
  let ([kind], tail) := Bindings.window 1 ts | none
  let key ← match kind with
    | .word w => some (Token.word w (continuous tail.rest))
    | .mark c => some (.mark c)
    | .digit _ => some .digit
    | .hash adjacent => some (.hash adjacent)
    | .arrow => some .arrow
    | _ => none
  return (key, tail.rest)

def readToken (c : Char) (cs : List Char) : Option (Token × List Char) :=
  match c, cs with
  | '\'', rest | '"', rest => quoted c rest
  | '?', '.' :: rest => some (.optional, rest)
  | '.', rest | '?', rest => some (.mark c, rest)
  | '=', '=' :: rest => some (.equality, rest)
  | '\\', rest => do
    let (n, tail) ← Names.escape rest
    if n == 0 || n == 35 || n == 8204 || n == 8205 then some (.badStart n, tail.rest)
    else common (c :: cs)
  | _, _ => common (c :: cs)

def scan : Nat → List Char → Option Tokens
  | 0, _ => none
  | n + 1, xs =>
    match Header.trim xs with
    | [] => some []
    | c :: cs => do
      let (tk, tail) ← readToken c cs
      return tk :: (← scan n tail)

inductive Scanned : List Char → Tokens → Prop where
  | done : Header.trim xs = [] → Scanned xs []
  | step : Header.trim xs = c :: cs → readToken c cs = some (tk, tail) →
      Scanned tail ts → Scanned xs (tk :: ts)

theorem scan_sound {fuel raw ts} (h : scan fuel raw = some ts) : Scanned raw ts := by
  induction fuel generalizing raw ts with
  | zero => cases h
  | succ n ih =>
    unfold scan at h
    cases start : Header.trim raw with
    | nil =>
      rw [start] at h
      cases h
      exact .done start
    | cons c cs =>
      rw [start] at h
      dsimp only at h
      cases item : readToken c cs with
      | none => rw [item] at h; cases h
      | some pair =>
        obtain ⟨tk, tail⟩ := pair
        rw [item] at h
        change (do return tk :: (← scan n tail)) = some ts at h
        cases more : scan n tail with
        | none => rw [more] at h; cases h
        | some toks =>
          rw [more] at h
          cases h
          exact .step start item (ih more)

abbrev Facts := List Observation

structure Notes where
  facts : Facts := []
  needs : List String := []
  deriving Repr

def Notes.merge (a b : Notes) : Notes := ⟨a.facts ++ b.facts, a.needs ++ b.needs⟩

def Notes.record (fact : Observation) : Notes := ⟨[fact], []⟩

def Notes.obligations (n : Notes) (environment : List String) : Facts :=
  n.facts ++ n.needs.map fun x => .resolved x environment

structure Component where
  descriptor : Element
  notes : Notes := {}
  deriving Repr

def privateNames : List Component → List String
  | [] => []
  | c :: cs => match c.descriptor.key with
    | .privateName w => w :: privateNames cs
    | _ => privateNames cs

/-- Binding is independent of order inside the class. The sole environment
    is constructed once, from all declarations in this complete body. -/
def requirements (cs : List Component) : Facts :=
  let env := privateNames cs
  let elements := cs.map Component.descriptor
  (elements.map Observation.element) ++ pairs elements ++
    (cs.flatMap fun c => c.notes.obligations env)

theorem declared {cs c w} (member : c ∈ cs) (name : c.descriptor.key = .privateName w) :
    w ∈ privateNames cs := by
  induction cs with
  | nil => cases member
  | cons a tail ih =>
    cases member with
    | head =>
      unfold privateNames
      rw [name]
      exact .head _
    | tail _ found =>
      have known := ih found
      unfold privateNames
      cases a.descriptor.key with
      | privateName _ => exact .tail _ known
      | _ => exact known

theorem resolution {cs c w} (h : ∀ q, q ∈ requirements cs → Allowed q)
    (member : c ∈ cs) (read : w ∈ c.notes.needs) : w ∈ privateNames cs := by
  have localRead : Observation.resolved w (privateNames cs) ∈
      c.notes.obligations (privateNames cs) :=
    List.mem_append_right _ (inMap (fun x => Observation.resolved x (privateNames cs)) read)
  have ok := h (.resolved w (privateNames cs))
    (List.mem_append_right _ (inFlatMap (fun k => k.notes.obligations (privateNames cs)) member localRead))
  cases ok with
  | resolved known => exact known

theorem declarations {cs} (h : ∀ q, q ∈ requirements cs → Allowed q) :
    (cs.map Component.descriptor).Pairwise Compatible :=
  pairs_sound fun q member => h q (List.mem_append_left _ (List.mem_append_right _ member))

/-- An escaped hash cannot introduce a PrivateIdentifier. A leading ZWJ,
    ZWNJ or NUL cannot serve as IdentifierStart either. -/
private def invalidStart (n : Nat) : Tokens → Key × Notes × Tokens
  | .word _ _ :: xs => (.computed, .record (.escapeStart n), xs)
  | xs => (.computed, .record (.escapeStart n), xs)

def key : Tokens → Option (Key × Notes × Tokens)
  | .word w _ :: ts => some (.publicName w.text, {}, ts)
  | .quoted w :: ts => some (.publicName w, {}, ts)
  | .mark '[' :: .word _ _ :: .mark ']' :: ts
  | .mark '[' :: .quoted _ :: .mark ']' :: ts => some (.computed, {}, ts)
  | .mark '[' :: .word _ _ :: .mark '.' :: .hash adjacent :: .word x _ :: .mark ']' :: ts =>
    some (.computed, ⟨[.privateToken adjacent], [x.text]⟩, ts)
  | .hash adjacent :: .word x _ :: ts =>
    some (.privateName x.text, .record (.privateToken adjacent), ts)
  | .hash _ :: .badStart n :: ts | .badStart n :: ts => some (invalidStart n ts)
  | _ => none

private def memberBase : Tokens → Option (Bool × Tokens)
  | .word _ _ :: .mark '.' :: .word _ _ :: .mark '(' :: .mark ')' :: xs => some (false, xs)
  | .word _ _ :: .mark '(' :: .mark ')' :: xs => some (false, xs)
  | .word x _ :: xs => some (x.raw "super", xs)
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .mark '{' :: .mark '}' ::
      .mark ')' :: .mark '(' :: .mark ')' :: xs => some (false, xs)
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .word _ _ ::
      .mark ')' :: .mark '(' :: .mark ')' :: xs => some (false, xs)
  | _ => none

private def afterDot (fromSuper : Bool) : Tokens → Option (Reference × Notes × Tokens)
  | .hash adjacent :: .word w _ :: xs =>
    let facts := if fromSuper then [Observation.superKey false] else []
    some (.privateMember w.text, ⟨.privateToken adjacent :: facts, [w.text]⟩, xs)
  | .badStart n :: .word w _ :: xs =>
    some (.privateMember w.text, .record (.escapeStart n), xs)
  | .word _ _ :: xs => some (.publicMember, {}, xs)
  | _ => none

def member (ts : Tokens) : Option (Reference × Notes × Tokens) := do
  let (fromSuper, rest) ← memberBase ts
  let (ref, notes, tail) ← match rest with
    | .mark '.' :: xs | .optional :: xs => afterDot fromSuper xs
    | _ => none
  match tail with
  | .mark '.' :: .word _ _ :: more => some (.publicMember, notes, more)
  | _ => some (ref, notes, tail)

def deleteOperand : Nat → Tokens → Option (Reference × Notes × Tokens)
  | 0, _ => none
  | n + 1, .mark '(' :: ts => do
    let (ref, notes, .mark ')' :: tail) ← deleteOperand n ts | none
    return (.grouped ref, notes, tail)
  | _ + 1, ts => member ts

def deleted : Tokens → Option (Notes × Tokens)
  | .word op _ :: xs => do
    guard (op.raw "delete")
    let (ref, notes, tail) ← deleteOperand 6 xs
    return ((Notes.record (.erase ref)).merge notes, tail)
  | _ => none

/-- Only punctuation-delimited lexical uses are observed. Ordinary member
    names and ordinary function bodies do not expose their arguments. -/
private def leaf : Tokens → Option (Occurrence × Tokens)
  | .word w _ :: .mark '(' :: .mark ')' :: rest => do
    guard (w.raw "super")
    some (.superCall, rest)
  | .word w _ :: rest => some (.identifier w.text, rest)
  | _ => none

private def inner : Tokens → Option (Occurrence × Tokens)
  | .word test _ :: .mark '?' :: .mark '{' :: .mark '}' :: .mark ':' :: xs => do
    guard (test.raw "true" || test.raw "false")
    let (child, more) ← leaf xs
    return (.nested child, more)
  | .mark '{' :: .mark '}' :: .equality :: xs => do
    let (child, more) ← leaf xs
    return (.nested child, more)
  | .word op line :: xs =>
    if op.raw "typeof" then do
      let (child, more) ← leaf xs
      return (.nested child, more)
    else leaf (.word op line :: xs)
  | _ => none

private def arrowBlock : Tokens → Option (Occurrence × Tokens)
  | .mark '{' :: .word kw _ :: .word _ _ :: .mark '=' :: .mark '(' :: .mark ')' ::
      .arrow :: xs => do
    guard (kw.raw "var")
    let (child, .mark ';' :: tail) ← leaf xs | none
    match tail with
    | .mark '}' :: rest
    | .word _ _ :: .mark '(' :: .mark ')' :: .mark ';' :: .mark '}' :: rest =>
      some (.arrow (.arrow child), rest)
    | _ => none
  | _ => none

def occurrence : Tokens → Option (Occurrence × Tokens)
  | .mark '(' :: .mark ')' :: .arrow :: .mark '{' :: xs => arrowBlock (.mark '{' :: xs)
  | .mark '(' :: .mark ')' :: .arrow :: xs =>
    (do
      let (child, more) ← inner xs
      return (.arrow child, more))
  | .word kw _ :: .mark '(' :: .mark ')' :: .mark '{' :: .word ret _ :: xs => do
    guard (kw.raw "function" && ret.raw "return")
    let (child, .mark ';' :: .mark '}' :: tail) ← leaf xs | none
    return (.function child, tail)
  | ts => inner ts

end JsProof.Test262.Negative.Classes

import Test262Numeral

/-!
A direct eval in a strict callback inherits strictness. Parsing the
entire input precedes the first write. Both assignments would be legal
in a non-strict eval without a directive prologue.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Numeral.Direct
open Values

structure Writes where
  first : Term
  last : Term
  deriving Lean.ToExpr

def store (name : String) (ts : Tokens) : Option (Term × Tokens) := do
  let ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: t := ts | none
  guard (name == x)
  let (rhs,t) ← Read.term t
  let ⟨.semi,_⟩ :: rest := t | none
  return (rhs,rest)

/-- No directives, nested functions, declarations or additional text
are allowed in the evaluated string. -/
def inspect (name : String) (str : Text) : Option Writes := do
  guard (str.all (· < 128))
  let ts ← Scanner.scan (str.length+1) true (str.map Char.ofNat)
  let (a,t) ← store name ts
  let (b,[]) ← store name t | none
  return ⟨a,b⟩

def parse : Tokens → Option Writes
  | [⟨.word "var",_⟩,⟨.word name,_⟩,⟨.semi,_⟩,
      ⟨.word "assert",_⟩,⟨.dot,_⟩,⟨.word "throws",_⟩,⟨.lp,_⟩,
      ⟨.word "SyntaxError",_⟩,⟨.comma,_⟩,⟨.word "function",_⟩,
      ⟨.lp,_⟩,⟨.rp,_⟩,⟨.lc,_⟩,⟨.word "eval",_⟩,⟨.lp,_⟩,
      ⟨.str src,_⟩,⟨.rp,_⟩,⟨.semi,_⟩,⟨.rc,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] =>
    if Realm.scriptIdentifier name then inspect name src else none
  | _ => none

def check (w : Writes) : Bool :=
  (value true w.first.raw).isSome && (value false w.last.raw).isSome &&
    (shape w.last.raw).any (·.legacy)

def LegacyLast (w : Writes) : Prop :=
  (∃ x, Denotes true w.first.raw x) ∧ (∃ y, Denotes false w.last.raw y) ∧
    ∃ a, shape w.last.raw = some a ∧ a.legacy = true

theorem check_iff {w : Writes} : check w = true ↔ LegacyLast w := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,admissible,admissible]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    cases tag : shape w.last.raw with
    | none => rw [tag] at h; cases h
    | some v =>
      rw [tag] at h
      exact ⟨a,b,v,tag,h⟩
  · rintro ⟨a,b,v,h,legacy⟩
    rw [h]
    exact ⟨⟨a,b⟩,legacy⟩

/-- Hand off both statements together after a successful parse. No
outcome is claimed when a numeral exceeds the rounding budget. -/
def enter (direct strict : Bool) (w : Writes) (s : Runtime.State)
    (run : Runtime.State → Writes → Runtime.Outcome) : Option Runtime.Outcome := do
  let mode := direct && strict
  let _ ← value mode w.first.raw
  let _ ← value false w.last.raw
  let tag ← shape w.last.raw
  if mode && tag.legacy then return Runtime.abrupt s .syntaxError
  return run s w

variable {w : Writes}

theorem before_writes (h : LegacyLast w) (s : Runtime.State) (run) :
    enter true true w s run = some (Runtime.abrupt s .syntaxError) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,a,ha,old⟩ := h
  obtain ⟨base,flag,digits⟩ := a
  change flag = true at old
  subst flag
  unfold enter
  dsimp only
  rw [Bool.true_and, value_iff.mpr hx,value_iff.mpr hy,ha]
  rfl

theorem admitted_without_inheritance {direct strict : Bool}
    (mode : (direct && strict) = false) (h : LegacyLast w) (s : Runtime.State) (run) :
    enter direct strict w s run = some (run s w) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,a,ha,_⟩ := h
  unfold enter
  rw [mode]
  dsimp only
  rw [value_iff.mpr (strict_implies_sloppy hx),value_iff.mpr hy,ha]
  rfl

def Pass (effective : String) : Prop :=
  ∃ ts w, LexedWith lexAll true effective ts ∧ parse ts = some w ∧ LegacyLast w ∧
    ∀ s run, enter true true w s run = some (Runtime.abrupt s .syntaxError)

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some w)
    (h : check w = true) : Pass (script true src) :=
  ⟨ts,w,lexedWith lexAll bind comment lex true,read,check_iff.mp h,before_writes (check_iff.mp h)⟩

end JsProof.Test262.Numeral.Direct

import Test262RegExpModifier

/-! The large modifier scripts can contain non-ASCII quoted values.
The preparatory split is untrusted. Every piece is checked with the
same byte scanner, at its actual byte offset and width. The first
piece starts at offset zero. Each nonempty continuation must start
with CR or LF. Insist on a full semicolon boundary after any token,
so no return, throw, partial declaration or partial assertion can
straddle the split. Parsing still sees every token in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifierParts

structure Slice where
  text : String
  start : Nat
  width : Nat
  tokens : Lex.Tokens
  deriving Lean.ToExpr

def scanAt (off width : Nat) (s : String) :=
  if off = 0 then RegExpUnicodeScan.initial width s
  else RegExpUnicodeScan.continuation off width s

def terminal (ts : Lex.Tokens) :=
  match ts.reverse with
  | [] | ⟨.semi,_,_⟩ :: _ => true
  | _ => false

def Slice.Valid (p : Slice) :=
  p.text.utf8ByteSize = p.width ∧ scanAt p.start p.width p.text = some p.tokens ∧
    terminal p.tokens = true

inductive Covered : Nat → List Slice → Prop where
  | nil : Covered n []
  | next {p : Slice} : n = p.start → p.Valid → Covered (p.start+p.width) ps →
      Covered n (p :: ps)

def join : List String → String
  | [] => ""
  | s :: ss => s ++ join ss

def tokens : List Slice → Lex.Tokens
  | [] => []
  | p :: ps => p.tokens ++ tokens ps

def read : Nat → List String → Option Lex.Tokens
  | _,[] => some []
  | off,s :: ss => do
    let ts ← scanAt off s.utf8ByteSize s
    if terminal ts then return ts ++ (← read (off+s.utf8ByteSize) ss)
    else none

def lex (ss : List String) (s : String) : Result Lex.Tokens :=
  if s = join ss then
    match read 0 ss with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported RegExp modifier boundary"
  else reject "syntax" "mismatched RegExp modifier segments"

theorem continued (positive : off ≠ 0) (ok : scanAt off width s = some ts) :
    ArrayScan.boundary (bytes s) := by
  rw [scanAt,ite_eq_right positive,RegExpUnicodeScan.continuation] at ok
  cases eq : bytes s with
  | nil => exact True.intro
  | cons c cs =>
    rw [eq] at ok
    by_cases line : c = '\n' ∨ c = '\r'
    · exact line
    · simp only [guard,ite_eq_right line] at ok
      cases ok

theorem closed (ok : terminal ts = true) : ArrayScan.restricted ts.reverse = false := by
  unfold terminal at ok
  split at ok
  next empty => rw [empty];rfl
  next _ _ _ hit => rw [hit];rfl
  next => cases ok

theorem exact_read (proof : Covered n ps) :
    read n (ps.map Slice.text) = some (tokens ps) := by
  induction proof with
  | nil => rfl
  | @next n p ps off part _ ih =>
    obtain ⟨width,scan,safe⟩ := part
    rw [List.map_cons,read,off,width,scan]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left safe,ih]
    rfl

theorem validated (binding : body = join (ps.map Slice.text)) (proof : Covered 0 ps) :
    lex (ps.map Slice.text) body = .ok (tokens ps) := by
  rw [lex,ite_eq_left binding,exact_read proof]

end JsProof.Test262.RegExpModifierParts

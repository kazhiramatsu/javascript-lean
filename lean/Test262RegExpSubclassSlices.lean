import Test262RegExpEscapeLoopScan

/-! Source parts can end after a semicolon, comma or closing brace.
Every continuation starts on a new line and every original byte
offset is checked. The closed parser checks adjacency of ellipses
and the entire contents of template tokens. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass.Slices

structure Slice where
  text : String
  start : Nat
  width : Nat
  tokens : Lex.Tokens
  deriving Lean.ToExpr

def scanAt (off width : Nat) (s : String) :=
  if off = 0 then RegExpEscapeLoopScan.initial width s
  else RegExpEscapeLoopScan.continuation off width s

def terminal (ts : Lex.Tokens) :=
  match ts.reverse with
  | [] | ⟨.semi,_,_⟩ :: _ | ⟨.comma,_,_⟩ :: _ | ⟨.rc,_,_⟩ :: _ => true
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
    | none => reject "syntax" "unsupported derived RegExp boundary"
  else reject "syntax" "mismatched derived RegExp segments"

theorem continued (positive : off ≠ 0) (ok : scanAt off width s = some ts) :
    ArrayScan.boundary (bytes s) := by
  rw [scanAt,ite_eq_right positive,RegExpEscapeLoopScan.continuation] at ok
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
  next _ _ _ hit => rw [hit];rfl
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

theorem validated {body : String} (binding : body = join (ps.map Slice.text)) (proof : Covered 0 ps) :
    lex (ps.map Slice.text) body = .ok (tokens ps) := by
  rw [lex,ite_eq_left binding,exact_read proof]

end JsProof.Test262.RegExpSubclass.Slices

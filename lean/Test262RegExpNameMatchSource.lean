import Test262RegExpNameMatch

/-! Whole-source replay with separate proofs for the long UTF-8
spellings and their token lists. A slice ends after a semicolon
or consists of trivia. Each nonempty continuation starts with a
line terminator so it cannot be swallowed by a line comment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameParts
open RegExpNameScan (Tokens)

structure Slice where
  text : String
  width : Nat
  tokens : Tokens
  deriving Lean.ToExpr

def scan (first : Bool) (n : Nat) (src : String) :=
  if first then RegExpNameScan.initial n src else RegExpNameScan.continuation 0 n src

def terminal (ts : Tokens) :=
  match ts.reverse with
  | [] | .semi :: _ => true
  | _ => false

structure Valid (first : Bool) (p : Slice) : Prop where
  size : p.text.utf8ByteSize = p.width
  read : scan first p.width p.text = some p.tokens
  closed : terminal p.tokens = true

inductive Covered : Bool → List Slice → Prop where
  | nil : Covered b []
  | next : Valid b p → Covered false ps → Covered b (p :: ps)

def tokens : List Slice → Tokens
  | [] => []
  | p :: ps => p.tokens ++ tokens ps

def join : List String → String
  | [] => ""
  | s :: ss => s ++ join ss

def read : Bool → List String → Option Tokens
  | _,[] => some []
  | first,s :: ss => do
    let ts ← scan first s.utf8ByteSize s
    if terminal ts then return ts ++ (← read false ss)
    else none

def lex (ss : List String) (s : String) : Result Tokens :=
  if s = join ss then
    match read true ss with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported named pattern boundary"
  else reject "syntax" "mismatched named pattern chunks"

theorem covered (proof : Covered b ps) :
    read b (ps.map Slice.text) = some (tokens ps) := by
  induction proof with
  | nil => rfl
  | next part _ ih =>
    rw [List.map_cons,read,part.size,part.read]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left part.closed,ih]
    rfl

theorem text_assoc (a b c : String) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact List.append_assoc _ _ _

theorem text_end (a : String) : a ++ "" = a := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact List.append_nil _

theorem joined (xs ys : List String) : join (xs ++ ys) = join xs ++ join ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,join,join,ih,text_assoc]

structure Spells (xs : List String) (s : String) : Prop where
  exact : s = join xs

theorem Spells.single (s : String) : Spells [s] s :=
  ⟨(text_end s).symm⟩

theorem Spells.pair (l : Spells xs x) (r : Spells ys y) (ok : x ++ y = z) :
    Spells (xs ++ ys) z := ⟨by rw [joined,← l.exact,← r.exact,ok]⟩

theorem validated (binding : Spells (ps.map Slice.text) body) (proof : Covered true ps) :
    lex (ps.map Slice.text) body = .ok (tokens ps) := by
  rw [lex,ite_eq_left binding.exact,covered proof]

end JsProof.Test262.RegExpNameParts

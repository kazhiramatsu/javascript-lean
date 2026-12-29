import Test262EvalSpacingText
import Test262LiteralSpaceRead

/-!
The inner eval input is a sequence of UTF-16 units. Between these two identifiers a nonempty gap containing a LineTerminator is required for ASI. For literal code the same character classification has a different role.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLineEval
open Values (Text)
open GeneratorMeta (V ascii str key unpack repack)
open AnnexProperty (allowed permit)
open LiteralSpace (isLine)
open BranchSyntaxEval (space skip skip_gap)

def hasBreak : Text → Bool
  | [] => false
  | u::us => if space u then isLine u || hasBreak us else false

def tailName := ascii "ghjk"
def start := ascii "var x = asdf"
def variableSource (gap : Text) := start ++ (gap ++ tailName)

def Separates (gap : Text) := gap.all space = true ∧ gap.any isLine = true

theorem check_break (ok : gap.all space = true) :
    hasBreak (gap ++ tailName) = gap.any isLine := by
  induction gap with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.cons_append,hasBreak,ite_eq_left ok.1,ih ok.2,List.any_cons]

def parseStatements (s : Text) : Option Unit := do
  let rest ← EvalSpacing.strip start s
  guard (skip rest = tailName)
  guard (hasBreak rest)

theorem parseStatements_iff :
    parseStatements s = some () ↔ ∃ gap, Separates gap ∧ s = variableSource gap := by
  constructor
  · intro ok
    obtain ⟨rest,first,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    have endName : skip rest = tailName := allowed last
    obtain ⟨gap,all,split⟩ := EvalSpacing.leading endName
    have yes := allowed ok
    rw [split,check_break all] at yes
    exact ⟨gap,⟨all,yes⟩,by rw [EvalSpacing.stripped first,split];rfl⟩
  · rintro ⟨gap,⟨all,yes⟩,rfl⟩
    have endName : skip (gap ++ tailName) = tailName := skip_gap all _
    exact repack (EvalSpacing.strips _ _) (repack (permit endName)
      (permit ((check_break all).trans yes)))

theorem single (u : Nat) : parseStatements (variableSource [u]) = some () ↔
    u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 := by
  constructor
  · intro hit
    unfold parseStatements variableSource at hit
    rw [EvalSpacing.strips] at hit
    obtain ⟨_,source,next⟩ := unpack hit
    cases source
    obtain ⟨_,_,endName⟩ := unpack next
    have line := allowed endName
    change hasBreak (u :: tailName) = true at line
    rw [hasBreak] at line
    split at line
    next =>
      change (isLine u || false) = true at line
      rw [Bool.or_false] at line
      exact (LiteralSpace.line_iff _).mp line
    next => cases line
  · rintro (rfl|rfl|rfl|rfl) <;> rfl

/-- A single unescaped BMP scalar inside single quotes. U+2028 and
U+2029 are valid string contents in edition 16. LF and CR are excluded. -/
def content (u : Nat) :=
  (u < 0xd800 ∨ (0xe000 ≤ u ∧ u < 65536)) ∧
    u ≠ 39 ∧ u ≠ 92 ∧ u ≠ 10 ∧ u ≠ 13

instance (u : Nat) : Decidable (content u) := by unfold content;infer_instance

def quoted (u : Nat) : Text := [39,u,39]

theorem encoded (ok : content u) : Text.encode u = [u] ∧ Text.Valid [u] := by
  have small : u < 65536 := by
    rcases ok.1 with h|h
    · exact Nat.lt_trans h (by decide)
    · exact h.2
  exact ⟨by rw [Text.encode,ite_eq_left small],Text.valid_singleton.mpr small⟩

inductive Term where
  | unit (u : Nat)
  | separated
  deriving Lean.ToExpr

def decode : Text → Option Term
  | [39,u,39] => if content u then some (.unit u) else none
  | s => do parseStatements s;pure .separated

inductive Parsed : Text → Term → Prop
  | unit (safe : content u) : Parsed (quoted u) (.unit u)
  | split (lines : Separates gap) : Parsed (variableSource gap) .separated

theorem decode_iff : decode s = some t ↔ Parsed s t := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    next =>
      split at ok
      next safe => cases ok;exact .unit safe
      next => cases ok
    next =>
      obtain ⟨⟨⟩,first,ok⟩ := unpack ok
      cases ok
      obtain ⟨_,yes,rfl⟩ := parseStatements_iff.mp first
      exact .split yes
  · intro seen
    cases seen with
    | unit ok =>
      rw [quoted,decode,ite_eq_left ok]
    | split lines =>
      change (parseStatements _ >>= _) = _
      exact repack (parseStatements_iff.mpr ⟨_,lines,rfl⟩) rfl

theorem mvs : decode (quoted 0x180e) = some (.unit 0x180e) ∧
    parseStatements (variableSource [0x180e]) = none := ⟨rfl,rfl⟩

end JsProof.Test262.StringLineEval

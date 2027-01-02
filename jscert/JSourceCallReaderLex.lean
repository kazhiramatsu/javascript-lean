import JSourceCallTreeParse

/-! Closed ASCII expression profile. Use the same identifier boundaries,
quote parser and line flags as Flow. Filtering precedes the scanner.
The alphabet excludes both slash and backslash, so comments and escape
spellings of a strict directive cannot be erased by tokenization.
Only the delimiter kind of a literal "use strict" is normalized. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

inductive Token where
  | self | function | x | strict | ret | loop | jump | yes | no
  | lp | rp | lc | rc | comma | semi | eq
  deriving DecidableEq, Repr

abbrev Tokens := List Token

def allowed (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') ||
  match c with
  | ' ' | '\t' | '\n' | '\r' | '\'' | '"' | '(' | ')' | '{' | '}' | ',' | ';' | '=' => true
  | _ => false

def classify : Flow.Reader.Kind → Option Token
  | .word "this" => some .self
  | .word "function" => some .function
  | .word "x" => some .x
  | .word "for" => some .loop
  | .word "continue" => some .jump
  | .word "return" => some .ret
  | .word "true" => some .yes
  | .word "false" => some .no
  | .str units =>
      if units = (bytes "use strict").map Char.toNat then some .strict else none
  | .lp => some .lp
  | .rp => some .rp
  | .lc => some .lc
  | .rc => some .rc
  | .comma => some .comma
  | .semi => some .semi
  | .eq => some .eq
  | _ => none

def project : Bool → Flow.Reader.Tokens → Option Tokens
  | _, [] => some []
  | afterReturn, t :: ts =>
    if afterReturn && t.line then none else do
      let k ← classify t.kind
      let more ← project (decide (k = .ret)) ts
      pure (k :: more)

def limit : Nat := 4096

def lex (source : String) : Option Tokens :=
  if source.utf8ByteSize ≤ limit && source.toList.all allowed then
    match Flow.Reader.lex source with
    | .ok ts => project false ts
    | .error _ => none
  else none

theorem lex_iff {s : String} {ts : Tokens} :
    lex s = some ts ↔ s.utf8ByteSize ≤ limit ∧ (∀ c ∈ s.toList, allowed c = true) ∧
      ∃ stream, Flow.Reader.lex s = .ok stream ∧ project false stream = some ts := by
  rw [lex]
  split
  · next ok =>
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    cases eq : Flow.Reader.lex s with
    | error => simp
    | ok stream =>
      exact ⟨fun h => ⟨ok.1,ok.2,stream,rfl,h⟩,fun ⟨_,_,_,eq,seen⟩ => Except.ok.inj eq ▸ seen⟩
  · next bad =>
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at bad
    exact ⟨fun h => (by cases h),fun h => False.elim (bad ⟨h.1,h.2.1⟩)⟩

theorem return_line {t : Flow.Reader.Token} (gap : t.line = true) (ts : Flow.Reader.Tokens) :
    project true (t :: ts) = none := by rw [project,gap]; rfl

theorem no_comments_or_escapes {s : String} {ts : Tokens} (ok : lex s = some ts) :
    '/' ∉ s.toList ∧ '\\' ∉ s.toList := by
  have every := (lex_iff.mp ok).2.1
  exact ⟨fun h => Bool.false_ne_true (every _ h),fun h => Bool.false_ne_true (every _ h)⟩

theorem overflow {s : String} (tooBig : limit < s.utf8ByteSize) : lex s = none := by
  rw [lex,ite_eq_right]
  exact fun h => Nat.not_le_of_gt tooBig (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.lex_iff
#print axioms JsProof.JSCert.Source.CallReader.return_line
#print axioms JsProof.JSCert.Source.CallReader.no_comments_or_escapes
#print axioms JsProof.JSCert.Source.CallReader.overflow

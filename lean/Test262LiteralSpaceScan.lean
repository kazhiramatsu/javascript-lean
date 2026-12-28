import Test262LiteralSpaceRead

/-!
An expression statement starting in the RegExp lexical goal. Preserve all whitespace as code units and project the line boundary onto the semicolon. The absence of an explicit semicolon or of intervening whitespace falls outside this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

structure Tokens where
  leading : Text
  literal : String
  between : Text
  trailing : Text
  deriving Lean.ToExpr, DecidableEq

def Tokens.newline (ts : Tokens) := ts.between.any isLine

theorem newline_iff (ts : Tokens) :
    ts.newline = true ↔ ∃ n ∈ ts.between, n = 10 ∨ n = 13 ∨ n = 8232 ∨ n = 8233 := by
  unfold Tokens.newline
  induction ts.between with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,mem,_⟩;cases mem
  | cons n ns ih =>
    rw [List.any_cons,Bool.or_eq_true,line_iff,ih]
    constructor
    · rintro (h | ⟨k,mem,h⟩)
      · exact ⟨n,.head _,h⟩
      · exact ⟨k,.tail _ mem,h⟩
    · rintro ⟨k,mem,h⟩
      cases mem with
      | head => exact .inl h
      | tail _ m => exact .inr ⟨k,m,h⟩

def token : Input → Option (String × Input)
  | '/' :: xs => do
    let (.word rx,_,tail) ← RegExpScan.token [] xs | none
    pure (rx,tail)
  | _ => none

theorem token_iff {cs rx tail} : token cs = some (rx,tail) ↔
    ∃ xs n, cs = '/'::xs ∧ RegExpScan.token [] xs = some (.word rx,n,tail) := by
  constructor
  · intro ok
    unfold token at ok
    split at ok
    next xs =>
      obtain ⟨⟨k,n,rest⟩,h,r⟩ := bind_some_iff.mp ok
      cases k with
      | word => cases r; exact ⟨xs,n,rfl,h⟩
      | _ => cases r
    next => cases ok
  · rintro ⟨xs,n,rfl,h⟩
    exact bind_some_iff.mpr ⟨_,h,rfl⟩

def scan (cs : Input) : Option Tokens := do
  let (before,rest) ← readGap cs
  let (literal,xs) ← token rest
  let (middle,';'::tail) ← readGap xs | none
  let (after,[]) ← readGap tail | none
  if middle.isEmpty then none else some ⟨before,literal,middle,after⟩

structure Scanned (cs : Input) (ts : Tokens) : Prop where
  parts : ∃ rest xs tail, Gap cs ts.leading rest ∧ token rest = some (ts.literal,xs) ∧
    Gap xs ts.between (';'::tail) ∧ Gap tail ts.trailing []
  separated : ts.between.isEmpty = false

theorem scan_iff {cs ts} : scan cs = some ts ↔ Scanned cs ts := by
  constructor
  · intro ok
    obtain ⟨⟨a,r⟩,h,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨lit,x⟩,k,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨b,u⟩,l,ok⟩ := bind_some_iff.mp ok
    split at ok
    next middle tail eq =>
      cases eq
      obtain ⟨⟨z,s⟩,j,ok⟩ := bind_some_iff.mp ok
      cases s with
      | cons => cases ok
      | nil =>
        change (if b.isEmpty then none else some (Tokens.mk a lit b z)) = _ at ok
        cases empty : b.isEmpty with
        | true => rw [empty] at ok; cases ok
        | false =>
          rw [empty] at ok
          cases ok
          exact ⟨⟨r,x,tail,gap_iff.mp h,k,gap_iff.mp l,gap_iff.mp j⟩,empty⟩
    next => cases ok
  · rintro ⟨⟨r,x,t,h,k,l,j⟩,notEmpty⟩
    refine bind_some_iff.mpr ⟨_,gap_iff.mpr h,bind_some_iff.mpr ⟨_,k,?_⟩⟩
    refine bind_some_iff.mpr ⟨_,gap_iff.mpr l,bind_some_iff.mpr ⟨_,gap_iff.mpr j,?_⟩⟩
    change (if ts.between.isEmpty then none else some ts) = _
    rw [notEmpty]
    rfl

def lex (body : String) : JsProof.Result Tokens :=
  match scan (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "expected a regexp literal, whitespace and a semicolon"

theorem lex_iff {body ts} : lex body = .ok ts ↔ Scanned (bytes body) ts := by
  rw [← scan_iff,lex]
  cases scan (bytes body) with
  | none => constructor <;> intro h <;> cases h
  | some data => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.LiteralSpace

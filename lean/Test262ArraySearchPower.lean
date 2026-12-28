import Test262ArraySearch
import Test262CompoundNumbers
import ObjectCompoundPower

/-!
ECMA-262 (2025) §§6.1.6.1.3, 21.3.2.26. Keeping the exact powers of
two representable does not force Math.pow to return that Number.
The shared scalar parser does not fold calls. This front end records
every permitted call and performs the subtraction in the Number model.
The executor sees a reduced integer only after its value is checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SearchScripts.Power
open Values
open Objects.Compound.Power (Engine ExactAt)
open JsProof.Test262.Compound

inductive Offset where
  | index (delta : Nat)
  | expected (delta : Nat)
  | length (delta : Nat)
  deriving Repr, Lean.ToExpr

def Offset.difference (v : Number) : Offset → Option Number
  | .index d | .expected d => ArithmeticNumber.sum v (Number.ofNat d).negate
  | .length d => ArithmeticNumber.sum (Number.ofNat d) v.negate

def Offset.original : Offset → List Lex.Kind
  | .index d => [.lb,.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma,.decimal 32,
      .rp,.sign true,.decimal d,.rb]
  | .expected d => [.comma,.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma,.decimal 32,
      .rp,.sign true,.decimal d]
  | .length d => [.colon,.decimal d,.sign true,.word "Math",.dot,.word "pow",.lp,
      .decimal 2,.comma,.decimal 32,.rp]

def Offset.reduced : Offset → List Lex.Kind
  | .index d => [.lb,.decimal (2^32-d),.rb]
  | .expected d => [.comma,.decimal (2^32-d)]
  | .length d => [.colon,.sign true,.decimal (2^32-d)]

def Offset.literal : Offset → Number
  | .index d | .expected d => Number.ofNat (2^32-d)
  | .length d => (Number.ofNat (2^32-d)).negate

def Offset.valid : Offset → Bool
  | .index d | .expected d => decide (d ≤ 2^32)
  | .length d => decide (d < 2^32)

def Offset.checked (q : Offset) : Bool :=
  q.valid && decide (q.difference (Number.ofNat (2^32)) = some q.literal)

inductive Piece where
  | keep (t : Lex.Kind)
  | offset (q : Offset)
  deriving Lean.ToExpr

def Piece.input : Piece → List Lex.Kind
  | .keep t => [t]
  | .offset q => q.original

def Piece.output : Piece → List Lex.Kind
  | .keep t => [t]
  | .offset q => q.reduced

def Piece.call : Piece → Option Offset
  | .keep _ => none
  | .offset q => some q

def pieces : List Lex.Kind → List Piece
  | [] => []
  | .lb :: .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 :: .comma ::
      .decimal 32 :: .rp :: .sign true :: .decimal d :: .rb :: tail =>
    .offset (.index d) :: pieces tail
  | .comma :: .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 :: .comma ::
      .decimal 32 :: .rp :: .sign true :: .decimal d :: tail =>
    .offset (.expected d) :: pieces tail
  | .colon :: .decimal d :: .sign true :: .word "Math" :: .dot :: .word "pow" :: .lp ::
      .decimal 2 :: .comma :: .decimal 32 :: .rp :: tail =>
    .offset (.length d) :: pieces tail
  | t :: tail => .keep t :: pieces tail

def calls (ps : List Piece) := ps.filterMap Piece.call

def ready (ps : List Piece) := (calls ps).all Offset.checked

def transformed (ts : Lex.Tokens) := pieces (ts.map Lex.Token.kind)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ps := transformed ts
  guard (ready ps)
  Parser.statements ts.length (ps.flatMap Piece.output)

def Reduced (f : Engine) (ps : List Piece) :=
  ∀ q ∈ calls ps, q.valid = true ∧
    q.difference (f (.ofNat 2) (.ofNat 32)) = some q.literal

private theorem every {xs : List Offset} {q : Offset}
    (member : q ∈ xs) (ok : xs.all Offset.checked = true) : q.checked = true := by
  induction member with
  | head =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ok.1
  | tail _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2

theorem reduced {ps : List Piece} {f : Engine} (ok : ready ps = true)
    (agree : calls ps ≠ [] → ExactAt f 2 32) : Reduced f ps := by
  intro q member
  have exactResult := agree (fun e => by rw [e] at member; cases member)
  have yes := every member ok
  rw [Offset.checked,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨yes.1,by unfold ExactAt at exactResult; rw [exactResult]; exact yes.2⟩

def Pass (uses : List Offset) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ps ss, LexedWith lexAll strict effective ts ∧
    ps.flatMap Piece.input = ts.map Lex.Token.kind ∧
    calls ps = uses ∧
    ∀ f, (uses ≠ [] → ExactAt f 2 32) →
      Reduced f ps ∧ Parser.statements ts.length (ps.flatMap Piece.output) = some ss ∧
      ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Lex.Tokens} {ss : List Statement} {uses}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts)
    (restore : (transformed ts).flatMap Piece.input = ts.map Lex.Token.kind)
    (requests : calls (transformed ts) = uses)
    (parsed : parse ts = some ss) (nonempty : ss ≠ []) (ok : check ss = true)
    (strict : Bool) : Pass uses strict (script strict src) := by
  subst uses
  refine ⟨ts,transformed ts,ss,lexedWith lexAll bind comment tokens strict,restore,rfl,?_⟩
  cases ready' : ready (transformed ts) with
  | false => simp only [parse,ready',guard,Bool.false_eq_true,ite_false] at parsed; cases parsed
  | true =>
    simp only [parse,ready',guard,ite_true] at parsed
    exact fun _ h => ⟨reduced ready' h,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.SearchScripts.Power

import Test262ExpressionEvalMath
import Test262ClassicForLabelRead

/-!
A complete chain is left-associated within each precedence level. Read a tighter expression after each recognized operator and reject a missing operand. The outermost production is bitwise OR. Tokens for || and |= never split into a pair of accepted tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ExpressionEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open GeneratorMeta (unpack repack)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '|','|'::_ | '|','='::_ => none
  | '|',cs => some (.symbol (.word "|"),cs)
  | c,cs => ClassicForLabel.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    pure (p.emit line (← scan n p.after t))

abbrev Reader := Tokens → Option (Expr × Tokens)

def atom : Reader
  | ⟨.number n,_⟩::ts => some (.literal n,ts)
  | ⟨.word "x",_⟩::ts => some (.variableX,ts)
  | _ => none

def unary : Reader
  | ⟨.minus,_⟩::ts => do
    let (e,t) ← atom ts
    pure (.negate e,t)
  | ts => atom ts

inductive Group where
  | product | addition | relational | equality | disjunction

def next : Group → Tokens → Option (Op × Tokens)
  | .product,⟨.star,_⟩::ts => some (.multiply,ts)
  | .addition,⟨.plus,_⟩::ts => some (.add,ts)
  | .relational,⟨.word ">",_⟩::ts => some (.greater,ts)
  | .equality,⟨.word "==",_⟩::ts => some (.loose,ts)
  | .equality,⟨.same,_⟩::ts => some (.strict,ts)
  | .disjunction,⟨.word "|",_⟩::ts => some (.bitOr,ts)
  | _,_ => none

def more (level : Group) (inner : Reader) : Nat → Expr → Reader
  | 0,_,_ => none
  | n+1,left,t =>
    match next level t with
    | none => some (left,t)
    | some (op,r) => do
      let (right,u) ← inner r
      more level inner n (.binary op left right) u

inductive Fold (level : Group) (inner : Reader) :
    Nat → Expr → Tokens → Expr × Tokens → Prop where
  | done : next level ts = none → Fold level inner (n+1) a ts (a,ts)
  | step : next level ts = some (op,r) → inner r = some (right,u) →
      Fold level inner n (.binary op left right) u out →
      Fold level inner (n+1) left ts out

theorem more_iff {level inner budget a ts out} :
    more level inner budget a ts = some out ↔ Fold level inner budget a ts out := by
  constructor
  · intro ok
    induction budget generalizing a ts with
    | zero => cases ok
    | succ n ih =>
      rw [more] at ok
      cases h : next level ts with
      | none =>
        rw [h] at ok
        cases ok
        exact .done h
      | some pair =>
        obtain ⟨op,r⟩ := pair
        rw [h] at ok
        obtain ⟨⟨b,u⟩,found,ok⟩ := unpack ok
        exact .step h found (ih ok)
  · intro h
    induction h with
    | done last => rw [more,last]
    | step seen read _ ih => rw [more,seen];exact repack read ih

def group (level : Group) (inner : Reader) : Reader := fun ts => do
  let (a,t) ← inner ts
  more level inner (t.length+1) a t

theorem grouped {level inner ts out} : group level inner ts = some out ↔
    ∃ a t, inner ts = some (a,t) ∧ Fold level inner (t.length+1) a t out := by
  constructor
  · intro h
    obtain ⟨⟨a,t⟩,first,rest⟩ := unpack h
    exact ⟨_,_,first,more_iff.mp rest⟩
  · rintro ⟨_,_,hit,rest⟩
    exact repack hit (more_iff.mpr rest)

def product := group .product unary
def addition := group .addition product
def relational := group .relational addition
def equality := group .equality relational
def expression := group .disjunction equality

end JsProof.Test262.ExpressionEval

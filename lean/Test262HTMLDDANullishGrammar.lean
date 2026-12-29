import Test262HTMLDDANullishOps

/-! Direct eval of a restricted Script containing a single expression.
First recognize a balanced superset in which ?? can occur beside && or
||. An unparenthesized mixture is the only diagnosed syntax error.
Unknown punctuation, names, incomplete expressions and unbalanced
delimiters stay unsupported. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.HTMLDDANullish
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open BinaryScript (Operator)

inductive Link where
  | coalesce | conjunction | disjunction
  | arithmetic (op : Objects.Compound.Binary)
  | relation (op : Objects.Relational.Op)
  | equal (strict invert : Bool)
  deriving Repr, Lean.ToExpr

def asLink : Operator → Option Link
  | .and => some .conjunction
  | .or => some .disjunction
  | .numeric op => some (.arithmetic op)
  | .order op => some (.relation op)
  | .equal s i => some (.equal s i)
  | .sequence | .set => none

def Link.operator : Link → Operator
  | .coalesce | .disjunction => .or
  | .conjunction => .and
  | .arithmetic op => .numeric op
  | .relation op => .order op
  | .equal s i => .equal s i

def link : Lexeme → Option Link
  | .word "??" => some .coalesce
  | t => (BinaryScript.Read.binary t).bind asLink

abbrev Input := List Lexeme

def inside : Nat → List Char → Option Input
  | _,[] => some []
  | 0,_::_ => none
  | n+1,' '::rest => inside n rest
  | n+1,'?'::'?'::rest => do return .word "??" :: (← inside n rest)
  | n+1,c::cs => do
    if '0' ≤ c && c ≤ '9' then return .number (c.toNat-48) :: (← inside n cs)
    guard (['(',')','|','&','^','=','!','<','>','+','-','*','/','%'].contains c)
    let (.symbol op,rest) ← BinaryScript.Lex.read false c cs | none
    return op :: (← inside n rest)

def nested (code : Text) : Option Input := do
  guard (code.all fun u => u < 128)
  inside code.length (code.map Char.ofNat)

inductive Tree where
  | literal (n : Nat)
  | group (e : Tree)
  | op (kind : Link) (left right : Tree)
  deriving Repr, Lean.ToExpr

abbrev ResultTree := Option (Tree × Input)

mutual
def expression : Nat → Nat → Input → ResultTree
  | 0,_,_ => none
  | n+1,minPower,.number x :: t => climb n minPower (.literal x) t
  | n+1,minPower,.lp :: t => do
    let (x,.rp :: rest) ← expression n 3 t | none
    climb n minPower (.group x) rest
  | _,_,_ => none

def climb : Nat → Nat → Tree → Input → ResultTree
  | 0,_,_,_ => none
  | _+1,_,x,[] => some (x,[])
  | n+1,minPower,x,t::ts => do
    let some op := link t | return (x,t::ts)
    if op.operator.power < minPower then return (x,t::ts)
    let (y,rest) ← expression n op.operator.right ts
    climb n minPower (.op op x y) rest
end

def readCode (code : Text) : Option Tree := do
  let ts ← nested code
  let (tree,[]) ← expression (2*ts.length+2) 3 ts | none
  return tree

inductive Family where
  | coalescing | logical
  deriving Repr

def Family.member : Family → Link → Bool
  | .coalescing,.coalesce => true
  | .logical,.conjunction | .logical,.disjunction => true
  | _,_ => false

-- A group terminates the search. A violation inside it is considered
-- separately by the recursive check on its own subexpression.
def free (f : Family) : Tree → Bool
  | .literal _ | .group _ => false
  | .op op x y => f.member op || free f x || free f y

def mixed (e : Tree) := free .coalescing e && free .logical e

def conflict : Tree → Bool
  | .literal _ => false
  | .group e => conflict e
  | .op op x y => mixed (.op op x y) || conflict x || conflict y

inductive Occurs (f : Family) : Tree → Prop where
  | here : f.member op = true → Occurs f (.op op x y)
  | left : Occurs f x → Occurs f (.op op x y)
  | right : Occurs f y → Occurs f (.op op x y)

theorem free_iff (f : Family) (e : Tree) : free f e = true ↔ Occurs f e := by
  induction e with
  | literal | group => exact ⟨fun eq => (by cases eq),fun h => by cases h⟩
  | op op x y lx ry =>
    rw [free,Bool.or_eq_true,Bool.or_eq_true,lx,ry]
    constructor
    · rintro ((h|h)|h)
      · exact .here h
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | here yes => exact .inl (.inl yes)
      | left yes => exact .inl (.inr yes)
      | right yes => exact .inr yes

inductive Conflict : Tree → Prop where
  | here : Occurs .coalescing (.op op x y) → Occurs .logical (.op op x y) →
      Conflict (.op op x y)
  | group : Conflict e → Conflict (.group e)
  | left : Conflict x → Conflict (.op op x y)
  | right : Conflict y → Conflict (.op op x y)

theorem conflict_iff (e : Tree) : conflict e = true ↔ Conflict e := by
  induction e with
  | literal => exact ⟨fun eq => (by cases eq),fun h => by cases h⟩
  | group e ih =>
    rw [conflict,ih]
    exact ⟨Conflict.group,fun | .group h => h⟩
  | op op x y lx ry =>
    rw [conflict,Bool.or_eq_true,Bool.or_eq_true,mixed,Bool.and_eq_true_iff,
      free_iff,free_iff,lx,ry]
    constructor
    · rintro ((⟨a,b⟩|h)|h)
      · exact .here a b
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | here a b => exact .inl (.inl ⟨a,b⟩)
      | left yes => exact .inl (.inr yes)
      | right yes => exact .inr yes

end JsProof.Test262.HTMLDDANullish

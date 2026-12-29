import Test262IteratorProposalFirst

/-! Closed, immutable bindings. A reference and a new literal do not
share an identity. Every Symbol call allocates a new local symbol,
including when two descriptions are identical. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalArrays
open Objects
open Values (Text)
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory root arrayProto)
open IteratorShape (ordinaryFunction)
open IteratorProposalValidation (Argument)

inductive Expr where
  | simple (v : Argument)
  | localRef (name : String)
  | symbol (description : Text)
  | poisonous
  deriving Lean.ToExpr, Repr

inductive Source where
  | localRef (name : String)
  | immediate (xs : List Expr)
  deriving Lean.ToExpr, Repr

inductive Init where
  | element (e : Expr)
  | array (xs : List Expr)
  deriving Lean.ToExpr, Repr

structure Declaration where
  name : String
  init : Init
  deriving Lean.ToExpr, Repr

structure Query where
  source : Source
  item : Expr
  skip : Argument
  expected : Bool
  deriving Lean.ToExpr, Repr

structure Program where
  declarations : List Declaration
  queries : List Query
  deriving Lean.ToExpr, Repr

structure Store where
  heap : Memory
  symbols : Symbols.Pool := []
  named : List (String × V) := []

def initial : Store := ⟨IteratorProposal.initial,[],[]⟩

def poisoned (s : Store) : V × Store :=
  let (first,t) := s.heap.allocate ordinaryFunction
  let (second,u) := t.allocate ordinaryFunction
  let o : Object := {prototype := some root, properties :=
    [(key "toString",.accessor (some first) none true true),
      (key "valueOf",.accessor (some second) none true true)]}
  let (i,h) := u.allocate o
  (.object i,{s with heap := h})

def freshSymbol (s : Store) (d : Text) : V × Store :=
  let next := Symbols.next s.symbols
  let entry := Symbols.Cell.localId s.symbols.length (some d)
  (.symbol next,{s with symbols := entry :: s.symbols})

theorem descriptions (s : Store) (a b : Text) :
    (freshSymbol s a).1 ≠ (freshSymbol (freshSymbol s a).2 b).1 := by
  intro eq
  have diff := Value.symbol.inj eq
  change Symbols.firstFree + s.symbols.length = Symbols.firstFree + (s.symbols.length + 1) at diff
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (Nat.add_left_cancel diff)

theorem distinct_objects (s : Store) :
    (poisoned s).1 ≠ (poisoned (poisoned s).2).1 := by
  intro eq
  have diff := Value.object.inj eq
  dsimp only [poisoned,Heap.allocate] at diff
  simp only [List.length_append,List.length_singleton] at diff
  exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 3)) diff

def eval (s : Store) : Expr → Option (V × Store)
  | .simple arg => do return (← arg.eval,s)
  | .localRef name => do return (← s.named.lookup name,s)
  | .symbol d => some (freshSymbol s d)
  | .poisonous => some (poisoned s)

def items : Store → List Expr → Option (List (Option V) × Store)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (v,t) ← eval s x
    let (rest,u) ← items t xs
    return (some v :: rest,u)

def array (s : Store) (xs : List Expr) : Option (ObjectId × Store) := do
  let (slots,t) ← items s xs
  let shape ← Arrays.literal (some arrayProto) slots
  let (i,h) := t.heap.allocate shape
  return (i,{t with heap := h})

def ArrayMade (s : Store) (xs : List Expr) (i : ObjectId) (t : Store) :=
  ∃ slots u shape h, items s xs = some (slots,u) ∧ Arrays.literal (some arrayProto) slots = some shape ∧
    u.heap.allocate shape = (i,h) ∧ u.heap.node i = none ∧ t = {u with heap := h}

theorem array_made {s xs i t} (ok : array s xs = some (i,t)) : ArrayMade s xs i t := by
  obtain ⟨⟨slots,u⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨shape,built,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨_,_,_,_,got,built,rfl,u.heap.allocate_fresh shape,rfl⟩

def source (s : Store) : Source → Option (ObjectId × Store)
  | .immediate xs => array s xs
  | .localRef name => do
    let .object i ← s.named.lookup name | none
    return (i,s)

inductive Chosen (s : Store) : Source → ObjectId → Store → Prop where
  | now : ArrayMade s xs i t → Chosen s (.immediate xs) i t
  | bound : s.named.lookup name = some (.object i) → Chosen s (.localRef name) i s

theorem chosen {s src i t} (ok : source s src = some (i,t)) : Chosen s src i t := by
  cases src with
  | immediate => exact .now (array_made ok)
  | localRef =>
    obtain ⟨v,lookup,eq⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object => cases eq; exact .bound lookup
    | _ => cases eq

def init (s : Store) : Init → Option (V × Store)
  | .element e => eval s e
  | .array xs => do
    let (i,t) ← array s xs
    return (.object i,t)

def declarations : Store → List Declaration → Option Store
  | s,[] => some s
  | s,d::rest => do
    let (v,t) ← init s d.init
    declarations {t with named := (d.name,v)::t.named} rest

end JsProof.Test262.IteratorProposalArrays

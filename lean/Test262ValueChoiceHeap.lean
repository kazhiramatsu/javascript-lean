import Test262ValueChoiceLaws
import Test262CompoundNumbers
import Test262AnnexPropertyHeap
import Test262FunctionNewRead
import Test262GeneratorMetaRealm

/-!
Fresh object and symbol identities, projected variable records, two throwing function bodies and exact bitwise operands. Neither ToBoolean nor nullish testing calls a user conversion method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)
open Values (Datum Text Number)
open GeneratorMeta (num ascii key str unpack repack)
open Objects (Object ObjectId Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

inductive Bits where
  | andBits | orBits | xorBits
  deriving Lean.ToExpr

def Bits.op : Bits → Objects.Compound.Binary
  | .andBits => .band
  | .orBits => .bor
  | .xorBits => .bxor

inductive Atom where
  | literal (v : Datum)
  | variableRead (name : String)
  | object (methods : Bool)
  | symbol
  | call (more : Bool)
  | bits (op : Bits) (left right : Nat)
  deriving Lean.ToExpr

abbrev Formula := Tree Atom

structure Functions where
  poison : Option Text := none
  more : Option Text := none
  deriving Lean.ToExpr

structure State where
  locals : List (String × V) := []
  functions : Functions := {}
  symbols : Nat := 0
  calls : List Bool := []

abbrev World := Heap State
abbrev Response := Outcome State V

def getLocal (x : String) : List (String × V) → Option V
  | [] => none
  | (k,v)::rest => if k = x then some v else getLocal x rest

def get (h : World) (x : String) := getLocal x h.extra.locals

def put (h : World) (x : String) (v : V) : World :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

theorem get_put (h : World) (x : String) (v : V) : get (put h x v) x = some v := by
  change getLocal x ((x,v)::h.extra.locals) = _
  rw [getLocal,ite_eq_left rfl]

theorem keep_other (h : World) (x y : String) (v : V) (different : x ≠ y) :
    get (put h x v) y = get h y := by
  change getLocal y ((x,v)::h.extra.locals) = _
  rw [getLocal,ite_eq_right different]
  rfl

def base (i : ObjectId) : Object := {prototype := some i}

def referenceProto := 2
def failureProto := 3

/-- Only the reachable prototype identities are represented. The
declarations of poison and morePoison have no user-defined receiver use. -/
def initial (f : Functions := {}) : World :=
  ⟨[{},GeneratorMeta.fn 0 "" 0,base 0,base 0],{functions := f}⟩

def errorNode (p : ObjectId) (s : Text) : Object :=
  {prototype := some p,properties := if p = failureProto then
    [(key "message",.fresh (.primitive (.text s)))] else []}

def raise (p : ObjectId) (s : Text) (h : World) : Response :=
  let (i,t) := h.allocate (errorNode p s)
  (.throwValue (.object i),t)

def hasPrototype (h : World) (p : ObjectId) : V → Bool
  | .object i =>
    match h.node i with
    | some o => decide (o.prototype = some p)
    | none => false
  | _ => false

theorem raised (p : ObjectId) (s : Text) (h : World) :
    let (c,t) := raise p s h
    c = .throwValue (.object h.nodes.length) ∧
    hasPrototype t p (.object h.nodes.length) = true ∧
    h.node h.nodes.length = none ∧ t.extra = h.extra := by
  dsimp only [raise]
  refine ⟨rfl,?_,Heap.allocate_fresh h {},rfl⟩
  change hasPrototype _ p (.object (h.allocate (errorNode p s)).1) = true
  rw [hasPrototype,Heap.node_allocate]
  exact decide_eq_true rfl

def plain (h : World) (o : Object) : Response :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def withMethods (h : World) : Response :=
  let (i,u) := h.allocate (GeneratorMeta.fn 1 "toString" 0)
  let (j,t) := u.allocate (GeneratorMeta.fn 1 "valueOf" 0)
  plain t {prototype := some 0,properties :=
    [(key "toString",.fresh (.object i)),(key "valueOf",.fresh (.object j))]}

def called (h : World) (more : Bool) :=
  {h with extra := {h.extra with calls := more::h.extra.calls}}

def read : Action State Atom
  | .literal d,h => some (.normal (.primitive d),h)
  | .variableRead x,h =>
    match get h x with
    | some v => some (.normal v,h)
    | none => some (raise referenceProto (ascii x) h)
  | .object false,h => some (plain h (base 0))
  | .object true,h => some (withMethods h)
  | .symbol,h =>
    some (.normal (.symbol h.extra.symbols),{h with extra :=
      {h.extra with symbols := h.extra.symbols+1}})
  | .call false,h => do
    let s ← h.extra.functions.poison
    pure (raise failureProto s (called h false))
  | .call true,h => do
    let s ← h.extra.functions.more
    pure (.throwValue (.primitive (.text s)),called h true)
  | .bits op x y,h => do
    let n ← Compound.ArithmeticNumber.run (.ofNat x) (.ofNat y) op.op
    pure (.normal (.primitive (.number n)),h)

theorem symbol_fresh (h : World) :
    ∃ t, read .symbol h = some (.normal (.symbol h.extra.symbols),t) ∧
      t.extra.symbols = h.extra.symbols+1 ∧ t.nodes = h.nodes ∧ t.extra.locals = h.extra.locals :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem reference {h x} (missing : get h x = none) :
    read (.variableRead x) h = some (raise referenceProto (ascii x) h) := by
  rw [read,missing]

theorem skips_methods (h : World) (rest : Formula) :
    eval read (.bin .coalesce (.leaf (.object true)) rest) h = some (withMethods h) := by
  rw [eval,eval]
  rfl

end JsProof.Test262.ValueChoice

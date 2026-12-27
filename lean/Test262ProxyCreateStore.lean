import Test262ProxyCreateSyntax

/-!
A proxy stores its call shape permanently. The optional active slots and the
revoker's private reference can both be cleared without changing that shape.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Shape where
  | ordinary
  | callable
  | constructor
  deriving Repr, DecidableEq

def Shape.canCall : Shape → Bool
  | .ordinary => false
  | _ => true

def Shape.canConstruct : Shape → Bool
  | .constructor => true
  | _ => false

def Shape.typeOf (s : Shape) := if s.canCall then str "function" else str "object"

inductive Entity where
  | ctor
  | factory
  | empty
  | data (k : Key) (v : Text)
  | function
  | eval
  | append (extra : Text)
  | proxy (id : Nat)
  | record (id : Nat)
  | revoker (id : Nat)
  deriving Repr

structure Cell where
  shape : Shape
  slots : Option (Entity × Entity)
  function : Option ObjectId
  held : Bool
  deriving Repr

def Cell.start (shape : Shape) (target handler : Entity) (revoker : Option ObjectId) : Cell :=
  ⟨shape,some (target,handler),revoker,revoker.isSome⟩

def Cell.revoke (c : Cell) : Cell :=
  if c.held then {c with held := false, slots := none} else c

def Cell.Linked (c : Cell) : Prop := c.held = (c.function.isSome && c.slots.isSome)

def cell : List Cell → Nat → Option Cell
  | [],_ => none
  | c::_,0 => some c
  | _::rest,n+1 => cell rest n

def clear : List Cell → Nat → List Cell
  | [],_ => []
  | c :: rest,0 => c.revoke :: rest
  | c :: rest,n+1 => c :: clear rest n

structure World where
  core : GeneratorMeta.World
  cells : List Cell := []
  vars : List (String × Entity) := []
  deriving Repr

def start (helper : Helpers) : World := { core := { helpers := helper } }

def binding (x : String) : List (String × Entity) → Option Entity
  | [] => none
  | (y,v) :: rest => if x == y then some v else binding x rest

def World.fresh (h : World) (x : String) := (binding x h.vars).isNone

def World.bind (h : World) (x : String) (v : Entity) : Option World := do
  guard (h.fresh x)
  return {h with vars := (x,v)::h.vars}

def World.resolve (h : World) : Ref → Option Entity
  | .ctor => some .ctor
  | .factory => some .factory
  | .named x => binding x h.vars
  | .proxy x => do
    let .record i ← binding x h.vars | none
    return .proxy i
  | .revoke x => do
    let .record i ← binding x h.vars | none
    return .revoker i

def World.object (h : World) : ObjectExpr → Option Entity
  | .empty => some .empty
  | .data k s => some (.data k s)
  | .function => some .function
  | .indirectEval => some .eval
  | .append s => some (.append s)
  | .reference r => h.resolve r

def World.operand (h : World) : Argument → Option (Option Entity)
  | .primitive _ => some none
  | .object x => do return some (← h.object x)

def World.shape (h : World) : Entity → Option Shape
  | .function | .ctor => some .constructor
  | .eval | .factory | .revoker _ => some .callable
  | .proxy i => do return (← cell h.cells i).shape
  | .empty | .data .. | .record _ | .append _ => some .ordinary

theorem cleared {xs i c} (hit : cell xs i = some c) :
    cell (clear xs i) i = some c.revoke := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    cases i with
    | zero => cases hit; rfl
    | succ i => exact ih hit

theorem clear_other {xs : List Cell} {i j} (distinct : j ≠ i) :
    cell (clear xs i) j = cell xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons y ys ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (distinct rfl)
      | succ _ => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih (fun eq => distinct (congrArg Nat.succ eq))

theorem new_cell (xs : List Cell) (c : Cell) : cell (xs ++ [c]) xs.length = some c := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem old_cell {xs i c} (hit : cell xs i = some c) (d : Cell) :
    cell (xs ++ [d]) i = some c := by
  induction xs generalizing i with
  | nil => cases hit
  | cons _ _ ih =>
    cases i with
    | zero => exact hit
    | succ i => exact ih hit
end JsProof.Test262.ProxyCreate

import Test262WithScope

/-!
ECMA-262 (2025) §14.7.5.9. Reuse each ordinary machine transition
through a structural edit during iteration. Inspect the paused state
only at the point where another key would be requested.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Context Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
structure Cursor where
  state : World
  loop : Loop
  pending : List String
  post : Stmt
  deriving Repr

def Cursor.machine (c : Cursor) : Machine :=
  ⟨c.state,[.enumerating c.loop c.pending,.next {} c.post],.signal .normal⟩

def cursor : Machine → Option Cursor
  | ⟨s,[.enumerating loop keys,.next ⟨[],0⟩ post],.signal .normal⟩ =>
    some ⟨s,loop,keys,post⟩
  | _ => none

def pause : Nat → Machine → Option Cursor
  | 0,_ => none
  | n+1,m => match step m with
    | some q => pause n q
    | none => cursor m

inductive Reaches : Machine → Machine → Prop where
  | here : Reaches m m
  | more : WithScope.Step m n → Reaches n fin → Reaches m fin

theorem cursor_exact {m c} (hit : cursor m = some c) : m = c.machine := by
  unfold cursor at hit
  split at hit
  · cases hit; rfl
  · cases hit

theorem pause_exact {budget m c} (hit : pause budget m = some c) :
    Reaches m c.machine ∧ step c.machine = none := by
  induction budget generalizing m with
  | zero => cases hit
  | succ n ih =>
    rw [pause] at hit
    cases h : step m <;> rw [h] at hit
    · cases cursor_exact hit; exact ⟨.here,h⟩
    · obtain ⟨run,stuck⟩ := ih hit
      exact ⟨.more (.byRule h) run,stuck⟩

def removed (i : Objects.ObjectId) : List Event → Option String
  | [] => none
  | .remove (some id) name true::rest => if id == i then some name else removed i rest
  | _::rest => removed i rest

def survivors (c : Cursor) (deleted : String) : List String :=
  c.pending.filter fun x => decide (x ≠ deleted)

def distinct : List String → Bool
  | [] => true
  | x::xs => !(xs.any fun y => decide (x = y)) && distinct xs

def Once : List String → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ Once xs

structure Schedule (keys order : List String) : Prop where
  occurs (x : String) : x ∈ order ↔ x ∈ keys
  unique : Once order

structure Context where
  cells : Cells
  globals : Cells
  index : String
  source : Option String
  body : Stmt
  deriving Repr

structure Plan where
  cursor : Cursor
  deleted : String
  ctx : Context
  deriving Repr

def Plan.keys (p : Plan) : List String := survivors p.cursor p.deleted

def context (c : Cursor) (cells : Cells) : Option Context := do
  let l := c.loop
  guard (l.ctx.receiver == 0)
  guard (WithScope.Cells.find cells l.name).isNone
  let some slot := WithScope.Cells.find c.state.global l.name | none
  guard (!slot.configurable)
  match l.ctx.scopes with
  | [] =>
    let .objectScope x body := l.body | none
    guard (x != l.name && c.state.object {} x == some l.obj)
    return ⟨cells,c.state.global,l.name,some x,body⟩
  | [owner] =>
    guard (owner == l.obj)
    return ⟨cells,c.state.global,l.name,none,l.body⟩
  | _ => none

def prepare (c : Cursor) : Option Plan := do
  let s := c.state
  guard (s.trace.any WithScope.Event.entered)
  let obj ← s.record c.loop.obj
  guard (decide (obj.role = WithScope.Role.ordinary))
  guard (c.loop.version == 0 && obj.version == 1)
  let deleted ← removed c.loop.obj s.trace
  guard (WithScope.Cells.find obj.cells deleted).isNone
  let keys := survivors c deleted
  guard (distinct keys && !keys.isEmpty)
  guard (keys.all fun x => (WithScope.Cells.find obj.cells x).isSome)
  return ⟨c,deleted,← context c obj.cells⟩
end JsProof.Test262.WithScopeTail

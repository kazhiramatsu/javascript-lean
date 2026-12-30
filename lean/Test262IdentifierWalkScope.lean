import Test262IdentifierWalkState

/-!
Capture the environment chain by record identity during function instantiation. The f1 local cell is created before textual initialization. An abrupt return stops execution, including when a later initializer contributed the hoisted name. A with record is added only for the enclosed read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierWalk
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V initial)
open Compound.Env (Record)

inductive Body where
  | direct
  | absent
  | before (value : Nat)
  | after (value : Nat)
  | dead (value : Nat)
  deriving Repr, Lean.ToExpr

def Body.nested : Body → Bool
  | .direct => false
  | _ => true

inductive Item where
  | initialize (value : Nat)
  | declaration
  | read | invoke
  deriving Repr, Lean.ToExpr

def Body.items : Body → List Item
  | .direct => [.read]
  | .absent => [.declaration,.invoke]
  | .before n => [.initialize n,.declaration,.invoke]
  | .after n => [.declaration,.initialize n,.invoke]
  | .dead n => [.declaration,.invoke,.initialize n]

def hoisted : List Item → Bool
  | [] => false
  | .initialize _ :: _ => true
  | _ :: rest => hoisted rest

def Body.expected (g : V) : Body → V
  | .direct | .absent => g
  | .dead _ => .undef
  | .before v | .after v => number v

def Body.owner : Body → Record
  | .direct | .absent => root
  | _ => .frame 1

def localFrame (strict : Bool) (p : Body) : FunctionReturn.Frame :=
  let initial := FunctionReturn.enter strict [] []
  if hoisted p.items then initial.assign "x" .undef else initial

def parent : List Record := [.frame 1,root]
def activate (nested : Bool) (captured : List Record) :=
  if nested then Record.frame 2 :: captured else captured

structure Closure where
  id : Nat
  captured : List Record

structure Entry where
  frame : FunctionReturn.Frame
  heap : Store
  closure : Option Closure

def enter (strict : Bool) (p : Body) (h : Store) : Entry :=
  let frame := localFrame strict p
  if p.nested then
    let (i,t) := FunctionNew.ordinary h "f2" 0
    ⟨frame.assign "f2" (.object i),t,some ⟨i,parent⟩⟩
  else ⟨frame,h,none⟩

def Entry.assign (s : Entry) (n : Nat) : Entry :=
  {s with frame := s.frame.assign "x" (number n)}

def atReturn (e : Entry) : Body → Entry
  | .before n | .after n => e.assign n
  | _ => e

def reach : List Item → Entry → Option (Entry × List Record)
  | [],_ => none
  | .initialize n::rest,e => reach rest (e.assign n)
  | .declaration::rest,e => reach rest e
  | .read::_,e => some (e,parent)
  | .invoke::_,e => do
    let c ← e.closure
    let some (.object i) := e.frame.get "f2" | none
    guard (i = c.id)
    return (e,.frame 2::c.captured)

theorem ignores_tail (s : Entry) (items : List Item) :
    reach (.invoke::items) s = reach [.invoke] s := rfl

def env (strict : Bool) (s : Entry) (name : String) : Compound.Env.Context Unit :=
  {context strict name with load := fun _ i => if i = 1 then s.frame.get name else none}

def Resolved (strict : Bool) (s : Entry) (name : String)
    (chain : List Record) (owner : Record) (v : V) :=
  let c := env strict s name
  Compound.Env.Resolves c s.heap chain (.normal (some owner),s.heap) ∧
  Compound.Env.read c s.heap (some owner) = some (.normal (owner,v),s.heap)

def Entered (strict : Bool) (p : Body) (h : Store) :=
  let e := enter strict p h
  let s := atReturn e p
  let chain := activate p.nested parent
  reach p.items e = some (s,chain) ∧
  e.frame.get "x" = (if hoisted p.items then some .undef else none) ∧
  (if p.nested then
    ∃ c, e.closure = some c ∧ s.closure = some c ∧ c.captured = parent ∧
      e.heap.node c.id = some (FunctionNew.ordinaryFunction "f2" 0 h.nodes.length) ∧
      h.node c.id = none ∧ s.frame.get "f2" = some (.object c.id)
   else s = e ∧ e.heap = h ∧ s.closure = none)

theorem entered (strict : Bool) (p : Body) (h : Store) : Entered strict p h := by
  have fresh := FunctionNew.pair h "f2" 0
  cases p with
  | direct => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | absent | before _ | after _ | dead _ =>
    refine ⟨?_,rfl,_,rfl,rfl,rfl,fresh.2.2.2.2.1,fresh.2.2.1,rfl⟩
    · let i := (FunctionNew.ordinary h "f2" 0).1
      have guardId : guard (f:=Option) (i = i) = some () := by
        unfold guard;rw [ite_eq_left rfl];rfl
      apply Assign.bind_some_iff.mpr
      exact ⟨_,guardId,rfl⟩

theorem unmasked (strict : Bool) (g : V) (p : Body) :
    let s := atReturn (enter strict p (ordinary g)) p
    Resolved strict s "x" (activate p.nested parent) p.owner (p.expected g) := by
  cases p <;> exact ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩

theorem nearer (g v : V) (p : Body) :
    let s := atReturn (enter false p (installed g v)) p
    let chain := activate p.nested parent
    Resolved false s "myObj" chain root (.object 5) ∧
    Get GlobalTop.absent s.heap 5 mask (.object 5) s.heap.nodes.length (.normal .undef,s.heap) ∧
    Resolved false s "x" (child::chain) child v ∧
    Resolved false s "x" chain p.owner (p.expected g) := by
  cases p <;> exact ⟨⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,get_iff.mpr rfl,
      ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,Compound.Env.resolve_iff.mp rfl,rfl⟩

end JsProof.Test262.IdentifierWalk

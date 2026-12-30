import Test262RegExpLiveCursor
import Test262RegExpCursorStoreEnvironment

/-! A synchronous nested for-of over fresh string arrays. Each pending
resume saves the actual iterator position. Inner loops and the body
receive the heap from the previous iterator result. The body is an
explicit parameter and consumes one counter value on success. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration
open RegExpDot (layout)

structure Axis where
  name : String
  values : List Text
  deriving Lean.ToExpr

def atoms (xs : List Text) : List Atom := xs.map fun s => .primitive (.text s)

structure Position where
  source : Option ObjectId
  kind : Indexed.Kind
  index : Nat
  deriving Lean.ToExpr

def position (z : Indexed.World State) : Position := ⟨z.cursor.source,z.cursor.kind,z.cursor.index⟩
def Position.resume (q : Position) (h : World) : Indexed.World State :=
  ⟨h,⟨q.source,q.kind,q.index⟩⟩

theorem resumed (z : Indexed.World State) : (position z).resume z.heap = z := rfl

inductive Task where
  | enter (xs : List Axis)
  | advance (name : String) (nested : List Axis) (pos : Position) (expected : List Objects.Value)
  deriving Lean.ToExpr

structure StateAt where
  heap : World
  row : Nat
  pending : List Task

abbrev Body := Nat → World → Option World
abbrev Effect := Nat → World → World → Prop

def advance (body : Body) : StateAt → Option StateAt
  | ⟨_,_,[]⟩ => none
  | ⟨h,n,.enter []::ks⟩ => do
    let t ← body n h
    return ⟨t,n+1,ks⟩
  | ⟨h,n,.enter (a::xs)::ks⟩ => do
    let (vs,z) ← RegExpLiveCursor.beginLoop (atoms a.values) h
    return ⟨z.heap,n,.advance a.name xs (position z) vs::ks⟩
  | ⟨h,n,.advance _ _ q []::ks⟩ => do
    let (j,z) ← Indexed.resume25 layout (q.resume h)
    if ArrayBody.finished z j then some ⟨z.heap,n,ks⟩ else none
  | ⟨h,n,.advance name xs q (x::vs)::ks⟩ => do
    let (j,z) ← Indexed.resume25 layout (q.resume h)
    if ArrayBody.active z j x then
      let t ← place z.heap name x
      return ⟨t,n,.enter xs::.advance name xs (position z) vs::ks⟩
    else none

inductive Move (body : Effect) : StateAt → StateAt → Prop where
  | call : body n h t → Move body ⟨h,n,.enter []::ks⟩ ⟨t,n+1,ks⟩
  | create {a : Axis} : RegExpLiveCursor.Began (atoms a.values) h vs z →
      Move body ⟨h,n,.enter (a::xs)::ks⟩ ⟨z.heap,n,.advance a.name xs (position z) vs::ks⟩
  | exit {q : Position} : Indexed.Step (Indexed.plain layout) (q.resume h) (j,z) →
      ArrayBody.finished z j →
      Move body ⟨h,n,.advance name xs q []::ks⟩ ⟨z.heap,n,ks⟩
  | yieldValue {q : Position} : Indexed.Step (Indexed.plain layout) (q.resume h) (j,z) →
      ArrayBody.active z j x → Placed z.heap name x t →
      Move body ⟨h,n,.advance name xs q (x::vs)::ks⟩
        ⟨t,n,.enter xs::.advance name xs (position z) vs::ks⟩

theorem moved {body : Body} {P : Effect} (link : ∀ {n h t}, body n h = some t → P n h t)
    (ok : advance body s = some u) : Move P s u := by
  obtain ⟨h,n,_|⟨k,ks⟩⟩ := s
  · cases ok
  cases k with
  | enter xs =>
    cases xs with
    | nil =>
      obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .call (link call)
    | cons =>
      obtain ⟨⟨_,_⟩,made,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .create (RegExpLiveCursor.began made)
  | advance name xs q vs =>
    cases vs with
    | nil =>
      obtain ⟨⟨j,z⟩,next,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only at rest
      split at rest
      next done => cases rest;exact .exit (Indexed.pure_step.mp next) done
      next => cases rest
    | cons =>
      obtain ⟨⟨j,z⟩,next,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only at rest
      split at rest
      next live =>
        obtain ⟨_,write,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        exact .yieldValue (Indexed.pure_step.mp next) live (placed write)
      next => cases rest

def walk (body : Body) : Nat → StateAt → Bool
  | 0,s => s.pending.isEmpty
  | fuel+1,s =>
    if s.pending.isEmpty then true else
    match advance body s with
    | none => false
    | some t => walk body fuel t

inductive Ran (body : Effect) : StateAt → World → Nat → Prop where
  | done : Ran body ⟨h,n,[]⟩ h n
  | next : Move body s u → Ran body u t n → Ran body s t n

theorem ended (done : s.pending.isEmpty = true) (P : Effect) : Ran P s s.heap s.row := by
  obtain ⟨h,n,ks⟩ := s
  cases ks with
  | nil => exact .done
  | cons => cases done

theorem ran {body : Body} {P : Effect} (link : ∀ {n h t}, body n h = some t → P n h t)
    (ok : walk body fuel s = true) : ∃ t n, Ran P s t n := by
  induction fuel generalizing s with
  | zero => exact ⟨_,_,ended ok P⟩
  | succ f ih =>
    rw [walk] at ok
    split at ok
    next yes => exact ⟨_,_,ended yes P⟩
    next =>
      cases hit : advance body s with
      | none => rw [hit] at ok;cases ok
      | some u =>
        rw [hit] at ok
        obtain ⟨_,_,result⟩ := ih ok
        exact ⟨_,_,.next (moved link hit) result⟩

end JsProof.Test262.RegExpCartesian

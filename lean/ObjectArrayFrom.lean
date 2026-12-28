import ObjectIteratorMoves
import ObjectArraySearchWindow

/-!
ECMA-262 (2025) §23.1.2.1. Array.from after evaluation of the
arguments. Input objects share one heap with the iterator and mapper.
Nullish inputs are explicit. Other primitive inputs need a separately
verified lookup or boxing rule. An unsupported operation never becomes
a JS throw. The algebra separates construction and the two writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}


structure Context where
  constructor : Value
  items : Value
  mapper : Value := .undef
  thisArg : Value := .undef
  symbol : SymbolId

structure Ops (S : Type) where
  hooks : Hooks S
  length : Heap S → ObjectId → Option (Outcome S Nat)
  construct : Heap S → Value → Option Nat → Option (Outcome S ObjectId)
  define : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)
  finish : Heap S → ObjectId → Nat → Option (Outcome S Unit)

inductive Phase where
  | complete | mapperCheck | getMethod | lengthRead | construct | openIterator | capture
  | tooLarge | pull (site : Spread.Access) | index | map | define | finish
  deriving Repr, DecidableEq

inductive Route where
  | arrayLike (owner size : Nat)
  | iterable (iter : Record)

inductive Frame where
  | start
  | lookup
  | checked (self : ObjectId) (method : Value)
  | length (self : ObjectId)
  | construct (self : ObjectId) (mode : Sum Nat Value)
  | acquire (target self : ObjectId) (method : Value)
  | capture (target it : ObjectId)
  | advance (target : ObjectId) (path : Route) (k : Nat)
  | map (target : ObjectId) (path : Route) (k : Nat) (v : Value)
  | define (target : ObjectId) (path : Route) (k : Nat) (v : Value)
  | finish (target : ObjectId) (n : Nat)
  | close (it : ObjectId) (origin : Phase) (why : Reason)
  | stop (origin : Phase) (result : Completion Value)

inductive Operation : Type → Type where
  | get (self : ObjectId) (key : Key) : Operation Value
  | call (fn self : Value) (args : List Value) : Operation Value
  | length (self : ObjectId) : Operation Nat
  | construct (ctor : Value) (size : Option Nat) : Operation ObjectId
  | capture (iter : ObjectId) : Operation Record
  | define (target : ObjectId) (k : Nat) (v : Value) : Operation Unit
  | finish (target : ObjectId) (n : Nat) : Operation Unit

inductive Action where
  | jump (q : Frame)
  | perform {α : Type} (op : Operation α) (ok : α → Frame) (fail : Reason → Frame)
  | pull (r : Record) (go : Move → Frame)
  | close (it : ObjectId) (origin : Phase) (why : Reason)
  | blocked

def fail (site : Phase) (why : Reason) : Frame := .stop site why.completion

def onError (path : Route) (site : Phase) (why : Reason) : Frame :=
  match path with
  | .arrayLike .. => fail site why
  | .iterable r => .close r.iterator site why

def afterMove (target : ObjectId) (r : Record) (k : Nat) : Move → Frame
  | .failed access err => fail (.pull access) err
  | .exhausted => .finish target k
  | .item v => .map target (.iterable r) k v

def callable (ops : Ops S) (h : Heap S) : Value → Bool
  | .object i => ops.hooks.callable h i
  | _ => false

def check (ops : Ops S) (h : Heap S) (self : ObjectId) : Value → Frame
  | .primitive .undef | .primitive .null => .length self
  | v => if callable ops h v then .construct self (.inr v)
      else .stop .getMethod .typeError

def action (ctx : Context) (ops : Ops S) (h : Heap S) : Frame → Action
  | .start => .jump <| if ctx.mapper = .undef ∨ callable ops h ctx.mapper = true
      then .lookup else .stop .mapperCheck .typeError
  | .lookup => match ctx.items with
    | .object id => .perform (.get id (.symbol ctx.symbol)) (.checked id) (fail .getMethod)
    | .primitive .null | .primitive .undef => .jump (.stop .getMethod .typeError)
    | _ => .blocked
  | .checked id fn => .jump (check ops h id fn)
  | .length id => .perform (.length id) (fun n => .construct id (.inl n)) (fail .lengthRead)
  | .construct id (.inl len) =>
    if len ≤ ArraySearch.limit then .perform (.construct ctx.constructor (some len))
      (fun target => .advance target (.arrayLike id len) 0) (fail .construct)
    else .blocked
  | .construct id (.inr method) => .perform (.construct ctx.constructor none)
      (fun target => .acquire target id method) (fail .construct)
  | .acquire target id fn => .perform (.call fn (.object id) [])
      (fun result => match result with
        | .object i => .capture target i
        | _ => .stop .openIterator .typeError) (fail .openIterator)
  | .capture target i => .perform (.capture i)
      (fun r => .advance target (.iterable r) 0) (fail .capture)
  | .advance target (.iterable r) k =>
    if k < ArraySearch.limit then .pull r (afterMove target r k)
    else .jump (.close r.iterator .tooLarge .typeError)
  | .advance target (.arrayLike id len) k =>
    if k < len then .perform (.get id (Assign.indexKey k)) (.map target (.arrayLike id len) k)
      (fail .index)
    else .jump (.finish target len)
  | .map target path k v =>
    if ctx.mapper = .undef then .jump (.define target path k v)
    else .perform (.call ctx.mapper ctx.thisArg [v,.primitive (.number (.ofNat k))])
      (.define target path k) (onError path .map)
  | .define target path k v =>
    .perform (.define target k v) (fun _ => .advance target path (k+1)) (onError path .define)
  | .finish target n => .perform (.finish target n)
      (fun _ => .stop .complete (.normal (.object target))) (fail .finish)
  | .close it origin why => .close it origin why
  | .stop .. => .blocked

end ArrayFrom

end JsProof.Objects.Iteration

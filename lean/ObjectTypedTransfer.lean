import ObjectTypedSpecies
import ObjectArraySearchWindow
import ObjectAssignBox

/-!
ECMA-262 2025 §23.2.3.26 and its two transfer branches.
The receiver slot check precedes offset conversion. A negative
displacement throws before buffer observation. Positive infinity
still permits target validation, source validation or length lookup.
The array-like branch caches the target length before these user
effects. Each individual typed write uses the later live state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

open ArraySearch (Offset truncate toLength)

structure Info where
  length : Nat
  big : Bool
  deriving DecidableEq, Repr

def branded (slots : Slots) (i : ObjectId) := (slots i).isSome

def inspect (slots : Slots) (load : Observe) (i : ObjectId) : Option Info := do
  let view ← slots i
  let w := witness load i view
  return ⟨← w.length,Species.big view.element⟩

structure Context where
  receiver : Value
  source : Value
  offset : Value := .undef

/-- The two projections of a view use internal slots only. Callers prove
them against their concrete geometry and every observable capacity. -/
structure Ops (S : Type) where
  has : ObjectId → Bool
  info : Heap S → ObjectId → Option Info
  calls : Calls S
  toNumber : Heap S → Value → Option (Outcome S Number)
  box : Heap S → Value → Option (Outcome S ObjectId)
  put : Heap S → ObjectId → Nat → Value → Option (Outcome S Unit)
  copy : Heap S → ObjectId → Nat → ObjectId → Nat → Option (Outcome S Unit)

inductive Phase where
  | require | offset | negative | target | source | box | getLength | length
  | range | kind | copy | get (i : Nat) | put (i : Nat) | result
  deriving DecidableEq, Repr

inductive Status where
  | typeError | rangeError | thrown (x : Value) | normal
  deriving DecidableEq, Repr

inductive Route where
  | typed (src : ObjectId) (big : Bool)
  | ordinary (src : ObjectId)

inductive Frame where
  | start
  | offset (dst : ObjectId)
  | target (dst : ObjectId) (atIndex : Option Nat)
  | source (dst : ObjectId) (limit : Info) (atIndex : Option Nat)
  | getLength (dst : ObjectId) (limit : Info) (atIndex : Option Nat) (src : ObjectId)
  | length (dst : ObjectId) (limit : Info) (atIndex : Option Nat) (src : ObjectId) (x : Value)
  | range (dst : ObjectId) (limit : Info) (atIndex : Option Nat) (route : Route) (count : Nat)
  | copy (dst : ObjectId) (atIndex : Nat) (src : ObjectId) (count : Nat)
  | read (dst : ObjectId) (atIndex : Nat) (src : ObjectId) (k left : Nat)
  | put (dst : ObjectId) (atIndex : Nat) (src : ObjectId) (k rest : Nat) (x : Value)
  | stop (phase : Phase) (status : Status)

inductive Operation : Type → Type where
  | number (x : Value) : Operation Number
  | box (x : Value) : Operation ObjectId
  | get (id : ObjectId) (key : Key) : Operation Value
  | put (dst : ObjectId) (k : Nat) (x : Value) : Operation Unit
  | copy (dst : ObjectId) (offset : Nat) (src : ObjectId) (n : Nat) : Operation Unit

inductive Action where
  | blocked
  | jump (next : Frame)
  | perform {α : Type} (op : Operation α) (phase : Phase) (cont : α → Frame)

def typed (has : ObjectId → Bool) : Value → Option ObjectId
  | .object i => if has i then some i else none
  | _ => none

def displacement (dst : ObjectId) : Offset → Frame
  | .negInfinity | .negative _ => .stop .negative .rangeError
  | .natural n => .target dst (some n)
  | .posInfinity => .target dst none

def choose (dst : ObjectId) (limit : Info) (start : Option Nat)
    (path : Route) (count : Nat) : Frame :=
  match start with
  | none => .stop .range .rangeError
  | some n =>
    if count+n > limit.length then .stop .range .rangeError
    else match path with
      | .ordinary src => .read dst n src 0 count
      | .typed src big => if big = limit.big then .copy dst n src count else .stop .kind .typeError

variable {S : Type}

def dispatch (ctx : Context) (ops : Ops S) (h : Heap S) (dst : ObjectId) (limit : Info)
    (start : Option Nat) : Action :=
  match typed ops.has ctx.source with
  | some i =>
    match ops.info h i with
    | none => .jump (.stop .source .typeError)
    | some source => .jump (.range dst limit start (.typed i source.big) source.length)
  | none => .perform (.box ctx.source) .box (.getLength dst limit start)

def action (ctx : Context) (ops : Ops S) (h : Heap S) : Frame → Action
  | .start =>
    match typed ops.has ctx.receiver with
    | none => .jump (.stop .require .typeError)
    | some dst => .jump (.offset dst)
  | .offset dst => .perform (.number ctx.offset) .offset fun x => displacement dst (truncate x)
  | .target dst start =>
    match ops.info h dst with
    | none => .jump (.stop .target .typeError)
    | some cap => .jump (.source dst cap start)
  | .source dst cap start => dispatch ctx ops h dst cap start
  | .getLength dst cap start i =>
    .perform (.get i Assign.lengthKey) .getLength (.length dst cap start i)
  | .length dst cap start i v =>
    .perform (.number v) .length fun x =>
      .range dst cap start (.ordinary i) (toLength (truncate x))
  | .range dst cap start path n => .jump (choose dst cap start path n)
  | .copy dst start i n =>
    .perform (.copy dst start i n) .copy fun _ => .stop .result .normal
  | .read _ _ _ _ 0 => .jump (.stop .result .normal)
  | .read dst start i k (n+1) =>
    .perform (.get i (Assign.indexKey k)) (.get k) (.put dst start i k n)
  | .put dst start i k n v =>
    .perform (.put dst (start+k) v) (.put k) fun _ => .read dst start i (k+1) n
  | .stop _ _ => .blocked

end JsProof.Objects.TypedArrays.Transfer

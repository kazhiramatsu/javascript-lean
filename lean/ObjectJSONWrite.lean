import ObjectJSONQuote
import ObjectJSONReviverMachine

/-! ECMA-262 (2026) §25.5.4. SerializeJSONProperty and its two collection
traversals. Host operations cover callable objects, internal slots,
numeric spelling and side effects. Exhaustion or an unsupported step
is none. An omitted member is the distinct outcome (.normal none,h). -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONWrite
open Values (Text Number)
open Reviver (Action thenDo)

inductive Prepared where
  | value (x : Value)
  | raw (source : Text)

structure Ops (S : Type) where
  getV : Heap S → Value → Text → Action S Value
  callable : ObjectId → Bool
  call : Heap S → ObjectId → Value → List Value → Action S Value
  unbox : Heap S → ObjectId → Action S Prepared
  isArray : Heap S → ObjectId → Action S Bool
  length : Heap S → ObjectId → Action S Nat
  keys : Heap S → ObjectId → Action S (List Text)
  number : Number → Option Text

inductive Filter where
  | all
  | call (id : ObjectId)
  | list (fields : List Text)
  deriving Repr, Lean.ToExpr

structure Settings where
  filter : Filter := .all
  gap : Text := []
  deriving Repr, Lean.ToExpr

structure Frame where
  settings : Settings
  stack : List ObjectId := []
  indent : Text := []

def Frame.inside (frame : Frame) (id : ObjectId) : Frame :=
  { frame with stack := id :: frame.stack, indent := frame.indent ++ frame.settings.gap }

variable {S : Type}

def field : Text := [116,111,74,83,79,78]
def jsonNull : Text := [110,117,108,108]

def possibleHook : Value → Bool
  | .object _ | .primitive (.big _) => true
  | _ => false

def hook (ops : Ops S) (key : Text) (v : Value) (s : Heap S) : Action S Value :=
  if possibleHook v then
    thenDo (ops.getV s v field) fun method t =>
      match method with
      | .object i =>
        if ops.callable i then ops.call t i v [.primitive (.text key)]
        else some (.normal v,t)
      | _ => some (.normal v,t)
  else some (.normal v,s)

def replace (ops : Ops S) (filter : Filter) (i : ObjectId)
    (k : Text) (v : Value) (s : Heap S) : Action S Value :=
  match filter with
  | .call f => ops.call s f (.object i) [.primitive (.text k),v]
  | _ => some (.normal v,s)

def unpack (ops : Ops S) (v : Value) (s : Heap S) : Action S Prepared :=
  match v with
  | .object i => ops.unbox s i
  | _ => some (.normal (.value v),s)

def prepare (ops : Ops S) (filter : Filter) (s : Heap S) (i : ObjectId)
    (k : Text) : Action S Prepared :=
  thenDo (ops.getV s (.object i) k) fun v t =>
    thenDo (hook ops k v t) fun x u =>
      thenDo (replace ops filter i k x u) (unpack ops)

def token (s : Heap S) (t : Text) : Action S (Option Text) :=
  if t.length ≤ 9007199254740991 then some (.normal (some t),s) else none

def atom (ops : Ops S) (s : Heap S) : Values.Datum → Action S (Option Text)
  | .text t => token s (quoted t)
  | .number x =>
    if x.isFinite then (ops.number x).bind (token s)
    else token s jsonNull
  | .null => token s jsonNull
  | .flag b => token s (if b then [116,114,117,101] else [102,97,108,115,101])
  | .undef => some (.normal none,s)
  | .big _ => some (.typeError,s)

def fields (ops : Ops S) (filter : Filter) (i : ObjectId)
    (array : Bool) (s : Heap S) : Action S (List Text) :=
  if array then
    thenDo (ops.length s i) fun n t => some (.normal ((List.range n).map Reviver.index),t)
  else
    match filter with
    | .list keys => some (.normal keys,s)
    | _ => ops.keys s i

def part (array : Bool) (gap key : Text) (value : Option Text) : List Text :=
  if array then [value.getD jsonNull]
  else
    match value with
    | none => []
    | some t => [quoted key ++ (if gap.isEmpty then [58] else [58,32]) ++ t]

def format (array : Bool) (frame : Frame) (parts : List Text) : Text :=
  let left := if array then 91 else 123
  let right := if array then 93 else 125
  let indent := frame.indent ++ frame.settings.gap
  if parts.isEmpty then [left,right]
  else if frame.settings.gap.isEmpty then left :: (List.intercalate [44] parts ++ [right])
  else left :: 10 :: (indent ++ List.intercalate (44::10::indent) parts ++
    10 :: (frame.indent ++ [right]))

abbrev Write (S : Type) := Frame → Heap S → ObjectId → Text → Action S (Option Text)

def members (write : Write S) (inner : Frame) (i : ObjectId) (array : Bool) :
    List Text → Heap S → Action S (List Text)
  | [],s => some (.normal [],s)
  | key::keys,s =>
    thenDo (write inner s i key) fun text t =>
      thenDo (members write inner i array keys t) fun tail u =>
        some (.normal (part array inner.settings.gap key text ++ tail),u)

def gather (write : Write S) (frame : Frame) (i : ObjectId) (array : Bool)
    (keys : List Text) (s : Heap S) : Action S (Option Text) :=
  thenDo (members write (frame.inside i) i array keys s) fun items t =>
    token t (format array frame items)

def repeats (i : ObjectId) (xs : List ObjectId) : Bool := xs.any (fun j => decide (i = j))

def container (ops : Ops S) (write : Write S) (frame : Frame) (i : ObjectId)
    (array : Bool) (s : Heap S) : Action S (Option Text) :=
  if repeats i frame.stack then some (.typeError,s)
  else thenDo (fields ops frame.settings.filter i array s) (gather write frame i array)

def emit (ops : Ops S) (write : Write S) (frame : Frame) :
    Prepared → Heap S → Action S (Option Text)
  | .raw text,s => token s text
  | .value (.primitive d),s => atom ops s d
  | .value (.symbol _),s => some (.normal none,s)
  | .value (.object i),s =>
    if ops.callable i then some (.normal none,s)
    else thenDo (ops.isArray s i) (container ops write frame i)

def run (ops : Ops S) : Nat → Write S
  | 0,_,_,_,_ => none
  | n+1,frame,s,i,k =>
    thenDo (prepare ops frame.settings.filter s i k) (emit ops (run ops n) frame)

def start (ops : Ops S) (fuel : Nat) (cfg : Settings) (proto : ObjectId)
    (s : Heap S) (v : Value) : Action S (Option Text) :=
  let (id,t) := s.allocate (Reviver.root proto v)
  run ops fuel { settings := cfg } t id []

end JsProof.Objects.JSONWrite

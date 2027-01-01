import FlowConversions
import ObjectArrayDescriptor
import ObjectDefineProperties

/-!
Array exotic writes and descriptor changes. The common store is the same
one used by calls, including writes made by a callback. A failed shrink
can still commit deletions. Numeric conversions with unrepresented effects
are blocked before any answer is produced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ArrayStore
open Objects (Descriptor Object)
open Objects.Arrays (build maxLength lengthOf changeSize element writeElement ordinary)
open Objects.Properties (Fields Entries)
open Objects.Assign (lengthKey indexKey)

def append (h : Heap) (o : Object) : Heap :=
  { (h.allocate o).2 with extra := {h.extra with arrays := h.nodes.length :: h.extra.arrays} }

def fresh (m : Module) (h : Heap) (n : Nat) : Heap :=
  append h (build (some (Module.arrayProto m)) n [])

def allocate (m : Module) (n : Nat) : Action Nat :=
  if n ≤ maxLength then
    .read fun s => .write {s with heap := fresh m s.heap n} (Act.pure s.heap.nodes.length)
  else Act.stop .rangeError

def asNumber (v : Val) : Action Values.Number :=
  match numericValue v with
  | none => .blocked "array length coercion"
  | some (.ok (.primitive (.number x))) => Act.pure x
  | _ => Act.stop .typeError

def store (s : World) (i : Nat) (r : Bool × Object) : Action Unit :=
  .write {s with heap := s.heap.setNode i r.2}
    (if r.1 then Act.pure () else Act.stop .typeError)

def resize (s : World) (i : Nat) (o : Object) (n : Nat) (w : Bool)
    (d : Fields) : Action Unit :=
  match d.value with
  | none => store s i (ordinary o d)
  | some v =>
    -- The two spec conversions coincide on effect-free primitives.
    Act.bind (asNumber v) fun x =>
      match Objects.Arrays.asLength x with
      | none => Act.stop .rangeError
      | some size => store s i (changeSize o n w d size)

def modify (s : World) (i : Nat) (k : Key) (d : Fields)
    (other : Object → Nat → Bool → Bool × Object) : Action Unit :=
  match s.heap.node i with
  | none => .blocked "missing array"
  | some o =>
    match lengthOf o with
    | none => .blocked "array invariant"
    | some (n,w) =>
      if k = lengthKey then resize s i o n w d
      else store s i (other o n w)

def write (s : World) (i : Nat) (k : Key) (v : Val) : Action Val :=
  let op := modify s i k {value := some v} (fun o n w => writeElement o n w k v)
  Act.bind op fun _ => Act.pure v

def install (i : Nat) (k : Key) (d : Fields) : Action Unit :=
  .read fun s => modify s i k d fun o n w =>
    match element o n w k d with
    | none => (false,o)
    | some t => (true,t)

def commit (i : Nat) : Entries → Action Val
  | [] => Act.pure (.object i)
  | (k,d)::ds => Act.bind (install i k d) fun _ => commit i ds

/-- CreateDataPropertyOrThrow on a new array bypasses inherited setters. -/
def create (i k : Nat) (v : Val) : Action Unit :=
  install i (indexKey k) {value := some v, writable := some true, enumerable := some true, configurable := some true}

def size (i n : Nat) : Action Unit :=
  install i lengthKey { value := some (num n) }

end JsProof.Flow.ArrayStore

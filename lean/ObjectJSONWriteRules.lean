import ObjectJSONWrite

/-! Heap-passing relations for JSON serialization. The Through rule
keeps the heap of the first abrupt result. Returned undefined entries
are filtered only after the per-property conversion finishes. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONWrite
open Values (Text)
open Reviver (Rule Through Fact)

variable {S : Type}

def Hook (ops : Ops S) (k : Text) (v : Value) (s : Heap S) : Rule S Value :=
  if possibleHook v then
    Through (Fact (ops.getV s v field)) fun method t =>
      match method with
      | .object i =>
        if ops.callable i then Fact (ops.call t i v [.primitive (.text k)])
        else fun out => out = (.normal v,t)
      | _ => fun out => out = (.normal v,t)
  else fun out => out = (.normal v,s)

def Replace (ops : Ops S) (filter : Filter) (i : ObjectId)
    (k : Text) (v : Value) (s : Heap S) : Rule S Value :=
  match filter with
  | .call f => Fact (ops.call s f (.object i) [.primitive (.text k),v])
  | _ => fun out => out = (.normal v,s)

def Unpack (ops : Ops S) (v : Value) (s : Heap S) : Rule S Prepared :=
  match v with
  | .object i => Fact (ops.unbox s i)
  | _ => fun out => out = (.normal (.value v),s)

def Prepare (ops : Ops S) (filter : Filter) (s : Heap S) (i : ObjectId)
    (k : Text) : Rule S Prepared :=
  Through (Fact (ops.getV s (.object i) k)) fun v t =>
    Through (Hook ops k v t) fun x u =>
      Through (Replace ops filter i k x u) (Unpack ops)

def Fields (ops : Ops S) (filter : Filter) (i : ObjectId)
    (array : Bool) (s : Heap S) : Rule S (List Text) :=
  if array then
    Through (Fact (ops.length s i)) fun n t =>
      fun out => out = (.normal ((List.range n).map Reviver.index),t)
  else
    match filter with
    | .list keys => fun out => out = (.normal keys,s)
    | _ => Fact (ops.keys s i)

abbrev Visit (S : Type) := Frame → Heap S → ObjectId → Text → Rule S (Option Text)

def Members (visit : Visit S) (inner : Frame) (i : ObjectId) (array : Bool) :
    List Text → Heap S → Rule S (List Text)
  | [],s => fun out => out = (.normal [],s)
  | k::ks,s =>
    Through (visit inner s i k) fun head t =>
      Through (Members visit inner i array ks t) fun tail u =>
        fun out => out = (.normal (part array inner.settings.gap k head ++ tail),u)

def Gather (visit : Visit S) (frame : Frame) (i : ObjectId) (array : Bool)
    (keys : List Text) (s : Heap S) : Rule S (Option Text) :=
  Through (Members visit (frame.inside i) i array keys s) fun parts t =>
    Fact (token t (format array frame parts))

def Container (ops : Ops S) (visit : Visit S) (frame : Frame) (i : ObjectId)
    (array : Bool) (s : Heap S) : Rule S (Option Text) :=
  if repeats i frame.stack then fun out => out = (.typeError,s)
  else Through (Fields ops frame.settings.filter i array s) (Gather visit frame i array)

def Emit (ops : Ops S) (visit : Visit S) (frame : Frame) :
    Prepared → Heap S → Rule S (Option Text)
  | .raw text,s => Fact (token s text)
  | .value (.primitive d),s => Fact (atom ops s d)
  | .value (.symbol _),s => fun out => out = (.normal none,s)
  | .value (.object i),s =>
    if ops.callable i then fun out => out = (.normal none,s)
    else Through (Fact (ops.isArray s i)) (Container ops visit frame i)

def Trace (ops : Ops S) : Nat → Visit S
  | 0,_,_,_,_ => fun _ => False
  | n+1,frame,s,i,k =>
    Through (Prepare ops frame.settings.filter s i k) (Emit ops (Trace ops n) frame)

def Starts (ops : Ops S) (fuel : Nat) (cfg : Settings) (proto : ObjectId)
    (s : Heap S) (v : Value) : Rule S (Option Text) :=
  let (id,t) := s.allocate (Reviver.root proto v)
  Trace ops fuel { settings := cfg } t id []

end JsProof.Objects.JSONWrite

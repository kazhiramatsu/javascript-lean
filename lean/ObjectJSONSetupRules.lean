import ObjectJSONSetup

/-! Ordered setup rules, including propagation of effects from
IsArray, LengthOfArrayLike, Get and object-to-primitive conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONSetup
open Values (Text)
open Reviver (Rule Through Fact)
open JSONWrite (Filter Settings)

variable {S : Type}

def Width (ops : Ops S) (s : Heap S) : Value → Rule S Text
  | .object i =>
    Through (Fact (ops.boxedSpace s i)) fun v t => fun out => out = (.normal (gap v),t)
  | v => fun out => out = (.normal (gap v),s)

def Item (ops : Ops S) (s : Heap S) : Value → Rule S (Option Text)
  | .primitive (.number n) => fun out =>
    ∃ key, ops.writer.number n = some key ∧ out = (.normal (some key),s)
  | .primitive (.text key) => fun out => out = (.normal (some key),s)
  | .object i => Fact (ops.boxedKey s i)
  | _ => fun out => out = (.normal none,s)

def ReadKeys (ops : Ops S) (i : ObjectId) :
    List Nat → List Text → Heap S → Rule S Filter
  | [],seen,s => fun out => out = (.normal (.list seen),s)
  | j::js,seen,s =>
    Through (Fact (ops.writer.getV s (.object i) (Reviver.index j))) fun v t =>
      Through (Item ops t v) fun key u =>
        ReadKeys ops i js (remember seen key) u

def Properties (ops : Ops S) (i : ObjectId) (array : Bool) (s : Heap S) : Rule S Filter :=
  if array then
    Through (Fact (ops.writer.length s i)) fun n t => ReadKeys ops i (List.range n) [] t
  else fun out => out = (.normal .all,s)

def Choose (ops : Ops S) (s : Heap S) : Value → Rule S Filter
  | .object i =>
    if ops.writer.callable i then fun out => out = (.normal (.call i),s)
    else Through (Fact (ops.writer.isArray s i)) (Properties ops i)
  | _ => fun out => out = (.normal .all,s)

def Plan (ops : Ops S) (s : Heap S) (replacer space : Value) : Rule S Settings :=
  Through (Choose ops s replacer) fun filter t =>
    Through (Width ops t space) fun pad u =>
      fun out => out = (.normal ⟨filter,pad⟩,u)

def Run (ops : Ops S) (fuel proto : Nat) (s : Heap S) (value replacer space : Value) :
    Rule S (Option Text) :=
  Through (Plan ops s replacer space) fun cfg t =>
    JSONWrite.Starts ops.writer fuel cfg proto t value

end JsProof.Objects.JSONSetup

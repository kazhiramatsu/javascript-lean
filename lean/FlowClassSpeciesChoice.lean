import FlowClassSearchMethods
import ObjectArraySpeciesTrace

/-! ArraySpeciesCreate. The classifier uses the current heap after each
    Get. All effectful methods are independent Flow continuations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SpeciesChoice
open Objects
open Objects.ArraySpecies (Ops ctorKey speciesKey normalize skip)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  isArray : ObjectId → Code S Q R Bool
  get : ObjectId → Key → Code S Q R Objects.Value
  fresh : Nat → Code S Q R ObjectId
  construct : ObjectId → Nat → Code S Q R ObjectId

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  isArray : ∀ i, Implements sys (m.isArray i) (fun h => ops.isArray h i)
  get : ∀ i k, Implements sys (m.get i k) (fun h => ops.get h i k)
  fresh : ∀ n, Implements sys (m.fresh n) (fun h => ops.fresh h n)
  construct : ∀ i n, Implements sys (m.construct i n) (fun h => ops.construct h i n)

variable {m : Methods S Q R} {ops : Ops S}

def finish (m : Methods S Q R) (ops : Ops S) (n : Nat) : Objects.Value → Code S Q R ObjectId
  | .primitive .undef => m.fresh n
  | .object i => .read fun h =>
    if (ops.kind h i).constructible then m.construct i n else .done .typeError
  | _ => .done .typeError

theorem finish_iff (ok : Models sys m ops) (n v) :
    Implements sys (finish m ops n v) (fun h => ArraySpecies.finish ops h n v) := by
  cases v with
  | primitive d =>
    cases d <;> first | exact ok.fresh n | exact Implements.done (Objects.Completion.typeError (A := Nat))
  | symbol => exact Implements.done (Objects.Completion.typeError (A := Nat))
  | object i =>
    intro h a t
    dsimp only [finish,ArraySpecies.finish]
    rw [Runs.read_iff]
    cases (ops.kind h i).constructible with
    | true => exact ok.construct i n
    | false => exact Implements.done (Objects.Completion.typeError (A := Nat))

def lookup (m : Methods S Q R) (ops : Ops S) (n i : Nat) : Code S Q R ObjectId :=
  .read fun h =>
    if skip ops h i then m.fresh n
    else next (m.get i speciesKey) fun v => finish m ops n (normalize v)

theorem lookup_iff (ok : Models sys m ops) (n i) :
    Implements sys (lookup m ops n i) (fun h => ArraySpecies.lookup ops h n i) := by
  intro h a t
  dsimp only [lookup,ArraySpecies.lookup]
  rw [Runs.read_iff]
  cases skip ops h i with
  | true => exact ok.fresh n
  | false => exact chain (ok.get i speciesKey) fun v => finish_iff ok n (normalize v)

def via (m : Methods S Q R) (ops : Ops S) (n : Nat) : Objects.Value → Code S Q R ObjectId
  | .object ctor => lookup m ops n ctor
  | v => finish m ops n v

theorem via_iff (ok : Models sys m ops) (n v) :
    Implements sys (via m ops n v) (fun h => ArraySpecies.via ops h n v) := by
  cases v with
  | object ctor => exact lookup_iff ok n ctor
  | symbol i => exact finish_iff ok n (.symbol i)
  | primitive d => exact finish_iff ok n (.primitive d)

end JsProof.Flow.SpeciesChoice

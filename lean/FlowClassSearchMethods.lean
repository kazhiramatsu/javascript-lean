import FlowClassToPrimitive
import ObjectArraySearchPrelude

/-! Array search on an effectful machine. The same dispatcher is used to
    read length and elements, and to coerce length and fromIndex. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.IndexSearch
open Objects
open Objects.ArraySearch (Request Ops Query Method Trail Offset)
open ObjectEffect (Code next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  box : Objects.Value → Code S Q R ObjectId
  get : ObjectId → Key → Code S Q R Objects.Value
  has : ObjectId → Key → Code S Q R Bool
  convert : Objects.Value → Code S Q R Offset

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  box : ∀ v, Implements sys (m.box v) (fun h => ops.box h v)
  get : ∀ i k, Implements sys (m.get i k) (fun h => ops.get h i k)
  has : ∀ i k, Implements sys (m.has i k) (fun h => ops.has h i k)
  convert : ∀ v, Implements sys (m.convert v) (fun h => ops.convert h v)

variable {m : Methods S Q R} {ops : Ops S}

def boxed (m : Methods S Q R) : Objects.Value → Code S Q R ObjectId
  | .primitive .null | .primitive .undef => .done .typeError
  | .object i => .done (.normal i)
  | v => m.box v

theorem boxed_iff (ok : Models sys m ops) (v) :
    Implements sys (boxed m v) (fun h => ArraySearch.toObject ops h v) := by
  cases v with
  | object i => exact Implements.done (Objects.Completion.normal i)
  | symbol => exact ok.box _
  | primitive v =>
    cases v <;> first | exact ok.box _ | exact Implements.done (.typeError : Objects.Completion ObjectId)

def read (m : Methods S Q R) (i : ObjectId) (key : Key) :
    Code S Q R (Option Objects.Value) :=
  Coercion.transform (m.get i key) (Outcome.map some)

theorem read_iff (ok : Models sys m ops) (i key) :
    Implements sys (read m i key) (fun h => ArraySearch.read ops h i key) :=
  ObjectEffect.map (ok.get i key) (Outcome.map some)

/-- Includes reads through holes. Index searches ask HasProperty first
    and feed the resulting heap to Get only on the present branch. -/
def probe (m : Methods S Q R) (method : Method) (i : ObjectId) (k : Nat) :
    Code S Q R (Option Objects.Value) :=
  let key := Objects.Assign.indexKey k
  match method with
  | .includes => read m i key
  | _ => next (m.has i key) fun present =>
      if present then read m i key else .done (.normal none)

theorem probe_iff (ok : Models sys m ops) (method i k) :
    Implements sys (probe m method i k) (fun h => ArraySearch.probe ops method h i k) := by
  cases method with
  | includes => exact read_iff ok i _
  | indexOf | lastIndexOf =>
    intro h a t
    let key := Assign.indexKey k
    refine ObjectEffect.chain
      (k := fun x => if x then read m i key else .done (.normal none))
      (g := fun x u => if x then ArraySearch.read ops u i key else some (.normal none,u))
      (ok.has i key) ?_
    intro present
    cases present
    · exact Implements.done (Objects.Completion.normal (none : Option Objects.Value))
    · exact read_iff ok i _

end JsProof.Flow.IndexSearch

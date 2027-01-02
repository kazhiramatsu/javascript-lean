import FlowTypedOwnEnumerate

/-! Convert each ordered key to an array element. A symbol stays a
symbol. The array construction may block at the length limit. Expose
its indexed descriptors, length and prototype on every successful run. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedOwn
open Objects (Key Object ObjectId)
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Keys (plan emit)
open Linear.Query (eval trace)
variable {w : Witness} {o : Object} {ks : List Key}
open Objects.TypedArrays.Keys (value dense Created)
variable {id : ObjectId}

def slots : List Key → Linear.Query.Op Objects.Arrays.Slots
  | [] => .done []
  | k::tail => .read fun _ => (slots tail).bind fun ys => .done (some (value k) :: ys)

theorem slots_eq (ks : List Key) : eval (slots ks) = some (dense ks) := by
  induction ks with
  | nil => rfl
  | cons k tail ih =>
    change eval ((slots tail).bind fun ys => .done (some (value k) :: ys)) = _
    rw [Linear.Query.bind,ih]
    rfl

def pack (ks : List Key) (id : ObjectId) : Linear.Query.Op Object :=
  (slots ks).bind fun cells => Linear.fetch (Objects.Arrays.literal (some id) cells) .done

theorem pack_eq (ks : List Key) (id : ObjectId) :
    eval (pack ks id) = Objects.Arrays.literal (some id) (dense ks) := by
  rw [pack,Linear.Query.bind,slots_eq]
  exact Linear.Query.read _

def array (w : Witness) (o : Object) (id : ObjectId) : Linear.Query.Op Object :=
  (keys w o).bind fun ks => pack ks id

theorem array_iff {result : Object} :
    VM.Trace Linear.expansion (VM.start (array w o id) ()) (VM.start (.done result) ()) ↔
    Objects.Arrays.literal (some id) (dense (plan w o).expand) = some result := by
  rw [trace,array,Linear.Query.bind,keys_eq]
  change eval (pack (plan w o).expand id) = _ ↔ _
  rw [pack_eq]

def Reflected (w : Witness) (o : Object) (id : ObjectId) :=
  let p := plan w o
  let out := p.object id
  VM.Trace Linear.expansion (VM.start (array w o id) ()) (VM.start (.done out) ()) ∧
  Objects.Arrays.lengthOf out = some (p.expand.length,true) ∧
  out.prototype = some id ∧
  ∀ i, i < Objects.Arrays.maxLength → out.own (Objects.Assign.indexKey i) =
    ((p.get i).map value).map Objects.Descriptor.fresh

theorem reflected_iff : Reflected w o id ↔ Created (plan w o) id :=
  and_congr array_iff Iff.rfl

end JsProof.Flow.TypedOwn

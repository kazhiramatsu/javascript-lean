import FlowBinaryEffect

/-!
Allocate before evaluating an object's fields. The initializer of each
field can throw and retains the preceding field writes. The immediate
form appends to the captured log before allocating the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {i : ObjectId} {fields : Fields}

def readName (x : String) : Term :=
  .read fun h => match BinaryScript.lookup h x with
    | some v => value v
    | none => raise .referenceError

theorem read_matches (x : String) :
    Implements sys (readName x) (fun h => reference h x) := by
  intro s result t
  rw [readName,Flow.Runs.read_iff]
  dsimp only [reference]
  cases BinaryScript.lookup s x with
  | none => exact raise_matches _
  | some v => exact value_matches _

def func (c : BinaryScript.Closure) : Term :=
  .read fun h => .write (generate h c).2 (value (generate h c).1)

theorem func_matches (c : BinaryScript.Closure) :
    Implements sys (func c) (fun h => createFunction h c) := by
  intro s result t
  rw [func,Flow.Runs.read_iff,Flow.Runs.write_iff]
  exact value_matches _

def field : FieldValue → Term
  | .constant v => value v
  | .emptyObject => .read fun h => .write (makeObject h []).2 (value (makeObject h []).1)
  | .method c => func c
  | .variableRef x => readName x

theorem field_matches (d : FieldValue) :
    Implements sys (field d) (fun h => fieldExpression h d) := by
  cases d with
  | constant => exact value_matches _
  | emptyObject =>
    intro s result t
    rw [field,Flow.Runs.read_iff,Flow.Runs.write_iff]
    exact value_matches _
  | method => exact func_matches _
  | variableRef => exact read_matches _

def fillFields (i : ObjectId) : Fields → Term
  | [] => value (.object i)
  | (k,d)::more => next (field d) fun v =>
    update (fun h => defineField h i k v) (fillFields i more)

theorem fill_matches (i : ObjectId) (fields : Fields) :
    Implements sys (fillFields i fields) (fill i fields) := by
  induction fields with
  | nil => exact value_matches _
  | cons d more ih =>
    obtain ⟨k,x⟩ := d
    exact next_matches (field_matches x) fun v => update_matches (fun h => defineField h i k v) ih

theorem fill_iff : Flow.Runs sys (fillFields i fields) h (.ok v) t ↔
    v = .object i ∧ Initialized i fields h t :=
  (fill_matches i fields).trans initialized_iff

def object (fields : Fields) : Term :=
  .read fun h =>
    let (i,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
    .write t (fillFields i fields)

theorem literal_matches (fields : Fields) :
    Implements sys (object fields) (fun h => literal h fields) := by
  intro s result t
  rw [object,Flow.Runs.read_iff]
  dsimp only
  rw [Flow.Runs.write_iff]
  exact fill_matches _ fields

def immediate (trace : String × Text) (k : Key) (c : BinaryScript.Closure) : Term :=
  update (fun h => appendTrace h trace.1 trace.2) (object [(k,.method c)])

theorem immediate_matches (trace : String × Text) (k : Key) (c : BinaryScript.Closure) :
    Implements sys (immediate trace k c) (fun h => immediateObject h trace k c) :=
  update_matches (fun h => appendTrace h trace.1 trace.2) (literal_matches [(k,.method c)])

theorem immediate_order {x : String} {old more : Text} {k : Key} {c : BinaryScript.Closure}
    (bound : BinaryScript.lookup h x = some (.primitive (.text old))) :
    Flow.Runs sys (immediate (x,more) k c) h r t ↔
    Flow.Runs sys (object [(k,.method c)]) (put h x (.primitive (.text (old ++ more)))) r t :=
  by
    rw [immediate,update,Flow.Runs.read_iff]
    dsimp only
    rw [writes bound]
    exact Flow.Runs.write_iff

end JsProof.Test262.BinaryComposition

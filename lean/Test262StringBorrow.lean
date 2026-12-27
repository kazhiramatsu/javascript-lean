import Test262StringHome
import ObjectArrayCreate

/-! Function.prototype.call forwards thisArg without boxing. The brand
check is performed by the target function. An incompatible receiver
allocates an error whose constructor belongs to that function's realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringHome
open Objects
open PrimitiveHome (key)
open BigIntMethod (Origin)
open Values (Text Datum)

abbrev Reply := Outcome BoxedBrand.Slots Objects.Value

def sees (h : World) (i : ObjectId) (name : String) (id : ObjectId) : Bool :=
  match search h i (key name) 3 with
  | some (some ⟨_,.data (.object j) ..⟩) => decide (j = id)
  | _ => false

theorem observes {id : ObjectId} (ok : sees h i name id = true) (this : Objects.Value)
    (call : Calls BoxedBrand.Slots) :
    Get call h i (key name) this 3 (.normal (.object id),h) := by
  rw [sees] at ok
  split at ok
  next hit =>
    have eq := of_decide_eq_true ok
    cases eq
    exact ⟨_,search_iff.mpr hit,.data⟩
  next => cases ok

def errorNode (o : Origin) : Object := {prototype := some (offset o+8)}

def raise (h : World) (o : Origin) : Reply :=
  let (i,t) := h.allocate (errorNode o)
  (.throwValue (.object i),t)

theorem thrown (node : Object) (s : Option Text) (o : Origin) :
    let h := world node s
    let t := (raise h o).2
    (raise h o).1 = .throwValue (.object h.nodes.length) ∧
    h.node h.nodes.length = none ∧ Read t h.nodes.length "constructor" (error o) 2 := by
  have proto : (world node s).node (offset o+8) = some (errorPrototype o) := by cases o <;> rfl
  refine ⟨rfl,Heap.allocate_fresh _ (errorNode o),?_⟩
  intro call
  exact ⟨_,.parent (Heap.node_allocate (world node s) (errorNode o)) rfl rfl
    (.own (d:=BoxedBrand.link (error o)) (Heap.allocate_preserves proto _) rfl),.data⟩

def invoke (r : Ref) (h : World) (this : Objects.Value) : Reply :=
  match BoxedBrand.invoke r.member.native h.extra this [] with
  | .typeError => raise h r.origin
  | result => (result,h)

theorem text (r : Ref) (h : World) (s : Text) :
    invoke r h (.primitive (.text s)) = (.normal (.primitive (.text s)),h) := by
  cases r with | mk origin m => cases m <;> rfl

theorem wrapper_text (r : Ref) (s : Text) :
    invoke r (world (wrapper s) (some s)) (.object receiver) =
      (.normal (.primitive (.text s)),world (wrapper s) (some s)) := by
  cases r with | mk origin m => cases m <;> rfl

theorem unbranded (r : Ref) (node : Object) :
    invoke r (world node) (.object receiver) = raise (world node) r.origin := by
  rw [invoke,BoxedBrand.absent (no_slot node)]

inductive Argument where
  | primitive (v : Datum)
  | symbol (description : Option Text)
  | boxed (units : Text)
  | fake (member : Member) (returned : Text)
  | array (values : List Datum)
  deriving Repr, Lean.ToExpr

def elements (ds : List Datum) : Arrays.Slots := ds.map (fun v => some (.primitive v))

def Argument.node : Argument → Object
  | .boxed s => wrapper s
  | .fake m _ => plain [(key m.name,.fresh (.object userFn))]
  | .array ds => Arrays.build (some arrayProto) (elements ds).length (elements ds)
  | _ => plain

def Argument.data : Argument → Option Text
  | .boxed s => some s
  | _ => none

def Argument.heap (x : Argument) := world x.node x.data

def Argument.thisArg (i : SymbolId) : Argument → Objects.Value
  | .primitive d => .primitive d
  | .symbol _ => .symbol i
  | _ => .object receiver

def Argument.valid : Argument → Bool
  | .array ds => decide ((elements ds).length ≤ Arrays.maxLength)
  | .boxed s => (BoxedBrand.Receiver.string s).valid
  | _ => true

theorem array_created {ds : List Datum} (ok : (Argument.array ds).valid = true) :
    Arrays.literal (some arrayProto) (elements ds) = some (Argument.array ds).node := by
  exact ite_eq_left (of_decide_eq_true ok)

def Argument.apply (r : Ref) (x : Argument) (i : SymbolId) := invoke r x.heap (x.thisArg i)

theorem symbol_independent (r : Ref) (x : Argument) (i j : SymbolId) :
    x.apply r i = x.apply r j := by cases x <;> rfl

theorem fake_never_runs (r : Ref) (member : Member) (body : Text) (i : SymbolId) :
    (Argument.fake member body).apply r i =
      raise (Argument.fake member body).heap r.origin := unbranded r _

end JsProof.Test262.StringHome

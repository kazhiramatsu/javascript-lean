import FlowKeyedConsume
import FlowClassEvents
import FlowLinearIsolate
import Test262KeyedTable

/-!
Plans consume expressions left to right. Allocation installs the
object before the reference is exposed. Local symbols advance the
pool, and interned symbols reuse the saved registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


abbrev Plan := Code KeyedTable.State

def allocateObject (o : Object) : Plan V :=
  .read fun s =>
    let (i,h) := s.heap.allocate o
    .write {s with heap := h} (.done (.object i))

theorem allocate_eq (o : Object) (s : KeyedTable.State) :
    effect (allocateObject o) s = some (make s o) := rfl

def literalArray (vs : List V) : Plan V :=
  fetch (Arrays.literal (some ObjectBox.Brand.array.prototype) (vs.map some)) allocateObject

theorem literal_eq (vs : List V) (s : KeyedTable.State) :
    effect (literalArray vs) s = dense s vs := by
  rw [literalArray,Flow.Linear.lookup,dense]
  rfl

def atom : Leaf → Plan V
  | .literal d => .done (.primitive d)
  | .localVar x => .read fun s => fetch (ObjectBox.lookup s.heap x) .done
  | .blank => allocateObject object
  | .field x v => allocateObject (object.put (.string x) (.fresh (.primitive v)))
  | .emptyArray => literalArray []
  | .symbol d => .read fun s =>
      let id := Symbols.next s.symbols
      let symbols := Symbols.Cell.localId s.symbols.length d::s.symbols
      .write {s with symbols} (.done (.symbol id))
  | .intern x => .read fun s =>
      let (id,symbols) := Symbols.intern x s.symbols
      .write {s with symbols} (.done (.symbol id))
  | .wellKnown c => .done (.symbol c.id)
  | .proto b => .read fun s => fetch (ObjectBox.read s.heap (ctor b) (key "prototype")) .done
  | .protoOf x => .read fun s =>
      fetch (bound s x) fun id =>
      fetch (Lineage.objectGet ObjectBox.realm s.heap (.object id)) fun
        | (.normal v,h) => .write {s with heap := h} (.done v)
        | _ => .blocked "expected normal prototype result"

theorem atom_eq (s : KeyedTable.State) (leaf : Leaf) : effect (atom leaf) s = value s leaf := by
  cases leaf with
  | localVar x | proto x => rw [atom,effect,Flow.Linear.lookup,value];rfl
  | emptyArray => exact literal_eq ..
  | protoOf x =>
    rw [atom,effect,Flow.Linear.lookup,value]
    cases bound s x with
    | none => rfl
    | some id =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases Lineage.objectGet ObjectBox.realm s.heap (.object id) with
      | none => rfl
      | some pair =>
        obtain ⟨r,h⟩ := pair
        cases r <;> rfl
  | _ => rfl

variable {A : Type} {plan : A → Plan V}
  {read : KeyedTable.State → A → Option (V × KeyedTable.State)} {terms more : List A}

def gather (plan : A → Plan V) := Flow.Events.compile plan

theorem gather_eq (law : ∀ s a, effect (plan a) s = read s a) (terms : List A)
    (s : KeyedTable.State) :
    effect (gather plan terms) s = collect read s terms := by
  induction terms generalizing s with
  | nil => rfl
  | cons a tail ih =>
    change effect ((plan a).bind fun v => (gather plan tail).bind fun vs => .done (v::vs)) s = _
    rw [Flow.Linear.sequence,law,collect]
    cases read s a with
    | none => rfl
    | some pair =>
      obtain ⟨u,t⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,ih]
      cases collect read t tail with
      | none => rfl
      | some _ => rfl

theorem gather_iff (law : ∀ s a, effect (plan a) s = read s a) :
    Trace (gather plan terms) s args t ↔ Collected read s terms args t := by
  rw [Trace,trace_iff,gather_eq law,collected_iff]

theorem arguments_append :
    Trace (gather plan (terms ++ more)) s args t ↔ ∃ left u right,
      Trace (gather plan terms) s left u ∧ Trace (gather plan more) u right t ∧
      args = left ++ right := Flow.Events.trace_append

end JsProof.Test262.KeyedTableComposition

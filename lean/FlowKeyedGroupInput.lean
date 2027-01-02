import FlowKeyedGroupMethods
import FlowKeyedConstructorBuild
import FlowKeyedProbeSeries

/-!
The input and the callback share one initial realm. Allocation of a
coercible key precedes argument evaluation. The iterable patch uses an
ordinary property write to that allocated receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


open KeyedConstructorComposition (fresh fresh_eq)

def values (ref : Option ObjectId) : List KeyedGroup.Expr → Query.Op (List V)
  | [] => .done []
  | e::es => fetch (KeyedGroup.eval ref e) fun a => (values ref es).bind fun vs => .done (a::vs)

theorem values_eq (ref : Option ObjectId) (es : List KeyedGroup.Expr) :
    Query.eval (values ref es) = evalList ref es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [values,Query.lookup,evalList]
    apply continue_eq
    intro _
    rw [Query.bind,ih];rfl

def array (vs : List V) : Code World V :=
  fetch (Arrays.literal (some ObjectBox.Brand.array.prototype) (vs.map some)) fun o =>
  (fresh o).bind fun i => .read fun h =>
    .write {h with extra := {h.extra with arrays := i::h.extra.arrays}} (.done (.object i))

theorem array_eq (vs : List V) (h : World) :
    effect (array vs) h = ObjectBox.literalArray h vs := by
  rw [array,ObjectBox.literalArray]
  apply Flow.Linear.lookup_eq;intro o
  rw [Flow.Linear.sequence,fresh_eq];rfl

def iterable (method : V) : Code World V :=
  (fresh KeyedTable.object).bind fun i =>
    (KeyedConstructorComposition.patch i KeyedConstructor.iteratorKey method).bind fun _ =>
      .done (.object i)

theorem iterable_eq (method : V) (h : World) :
    effect (iterable method) h = (do
      let (i,t) := h.allocate KeyedTable.object
      let z ← KeyedConstructor.patch t i KeyedConstructor.iteratorKey method
      return (.object i,z)) := by
  rw [iterable,Flow.Linear.sequence,fresh_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,KeyedConstructorComposition.patch_eq];rfl

def input (ref : Option ObjectId) : KeyedGroup.Source → Code World V
  | .array es => ask (values ref es) array
  | .string text => .done (.primitive (.text text))
  | .missing d => iterable (.primitive d)
  | .nextThrows =>
    let o := KeyedTable.object.put KeyedConstructor.iteratorKey (.fresh (.object valuesFn))
    (fresh (o.put Keyed.Constructor.nextKey (.fresh (.object nextFn)))).bind fun i => .done (.object i)
  | .endless _ => iterable (.object valuesFn)

theorem input_eq (ref : Option ObjectId) (src : KeyedGroup.Source) (h : World) :
    effect (input ref src) h = makeArgument h ref src := by
  cases src with
  | array =>
    rw [input,ask_eq,values_eq,makeArgument]
    exact continue_eq fun vs => array_eq vs h
  | string | nextThrows => rfl
  | missing | endless => exact iterable_eq ..

def callback : Body → Code World V
  | .primitive d => .done (.primitive d)
  | .blank => (fresh KeyedTable.object).bind fun i => .done (.object i)
  | _ => .done (.object cbFn)

theorem callback_eq (cb : Body) (h : World) :
    effect (callback cb) h = some (makeCallback h cb) := by cases cb <;> rfl

def refOf : Option Coercer → Code World (Option ObjectId)
  | none => .done none
  | some _ => (fresh objectKey).bind fun i => .done (some i)

theorem ref_eq (obj : Option Coercer) (h : World) :
    effect (refOf obj) h = some (initRef h obj) := by cases obj <;> rfl

def setup (x : Exercise) : Query.Op (Request × Memory) :=
  (isolate (realm x) (refOf x.object)).bind fun (ref,h) =>
  (KeyedTableComposition.expect h (owner x.mode) (key "groupBy") (.object groupFn)).bind fun _ =>
  (isolate h (input ref x.source)).bind fun (items,t) =>
  (isolate t (callback x.callback)).bind fun (cb,u) =>
    .done (⟨items,cb⟩,⟨u.nodes,{base := u.extra,input := items,ref := ref}⟩)

theorem setup_eq (x : Exercise) : Query.eval (setup x) = KeyedGroup.setup x := by
  rw [setup,Query.bind,Query.run,ref_eq,KeyedGroup.setup]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,KeyedTableComposition.expect_eq]
  apply continue_eq
  intro _
  rw [Query.bind,Query.run,input_eq]
  apply continue_eq
  rintro ⟨items,t⟩
  rw [Query.bind,Query.run,callback_eq];rfl

end JsProof.Test262.KeyedGroupComposition

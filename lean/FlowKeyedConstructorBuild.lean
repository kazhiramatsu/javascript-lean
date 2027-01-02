import FlowKeyedConstructionLaunch
import FlowKeyedRecordFields
import Test262KeyedConstructor

/-!
Build the custom iterable in three phases. An optional getter on a
specific array element is distinct from a throwing iterator value getter.
Both iterator and adder replacement use ordinary receiver-sensitive Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstructorComposition
open Values Objects Flow.Linear KeyedConstructor
open GeneratorMeta (V key repack unpack)
open KeyedTable (Brand Leaf)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedConstructor.State} {h u : World} {x : Exercise}
  {out : End Registers} {fuel : Nat} {cmd : Cmd} {scope : KeyedConstructor.Scope}
  {xs ys : List Cmd} {p : KeyedConstructor.Program} {strict helpers : Bool}


def patch (i : ObjectId) (k : Key) (v : V) : Code World Unit :=
  .read fun h =>
  (KeyedRecordComposition.set i k v h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "cannot replace property"

theorem patch_eq (i : ObjectId) (k : Key) (v : V) (h : World) :
    store (patch i k v) h = KeyedConstructor.patch h i k v := by
  rw [patch,store_read,store_bind,KeyedRecordComposition.set_eq,KeyedConstructor.patch]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal b => cases b <;> rfl
  | _ => rfl

def fresh (o : Object) : Code World ObjectId :=
  .read fun h => .write (h.allocate o).2 (.done (h.allocate o).1)

theorem fresh_eq (o : Object) (h : World) : effect (fresh o) h = some (h.allocate o) := rfl

def install (pair : KeyedConstructor.Pair) : Code World Access :=
  fetch (Arrays.literal (some ObjectBox.Brand.array.prototype) ((args pair).map some)) fun o =>
  (fresh o).bind fun i =>
  (fresh (ObjectBox.functionObject 0)).bind fun fn =>
  (update fun h => ClassBuild.define h i (Assign.indexKey pair.index) (getter fn)).bind fun _ =>
    .done ⟨i,fn,pair.error⟩

theorem install_eq (pair : KeyedConstructor.Pair) (h : World) :
    effect (install pair) h = KeyedConstructor.install h pair := by
  rw [install,KeyedConstructor.install]
  apply lookup_eq;intro o
  rw [Flow.Linear.sequence,fresh_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,fresh_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,update_eq];rfl

def declare : Option KeyedConstructor.Pair → Code World (Option Access)
  | none => .done none
  | some pair => (install pair).bind fun a => .done (some a)

theorem declare_eq (arg : Option KeyedConstructor.Pair) (h : World) :
    effect (declare arg) h = declared h arg := by
  cases arg with
  | none => rfl
  | some => rw [declare,Flow.Linear.sequence,install_eq,declared];rfl

def source : Factory → Code World Source
  | .blank => (fresh KeyedTable.object).bind fun i => .done ⟨i,none⟩
  | .undefined => (fresh (KeyedTable.object.put iteratorKey (.fresh .undef))).bind fun i =>
    .done ⟨i,none⟩
  | .custom .. =>
    (fresh KeyedTable.object).bind fun i =>
    (fresh (ObjectBox.functionObject 0)).bind fun fn =>
    (patch i iteratorKey (.object fn)).bind fun _ => .done ⟨i,some fn⟩

theorem source_eq (factory : Factory) (h : World) :
    effect (source factory) h = prepare h factory := by
  cases factory with
  | blank | undefined => rfl
  | custom =>
    rw [source,prepare,Flow.Linear.sequence,fresh_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,fresh_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [resume,patch_eq];rfl

def overrideAdder : Option (Brand × ErrorName) → Code World (Option (ObjectId × ErrorName))
  | none => .done none
  | some (b,e) =>
    (fresh (ObjectBox.functionObject 0)).bind fun fn =>
    (patch (KeyedTable.proto b) (methodKey b) (.object fn)).bind fun _ => .done (some (fn,e))

theorem override_eq (arg : Option (Brand × ErrorName)) (h : World) :
    effect (overrideAdder arg) h = overrideMethod h arg := by
  cases arg with
  | none => rfl
  | some pair =>
    cases pair
    rw [overrideAdder,overrideMethod,Flow.Linear.sequence,fresh_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [resume,patch_eq];rfl

def setup (plan : Setup) : Code World KeyedConstructor.Scope :=
  (declare plan.pair).bind fun pair =>
  (source plan.source).bind fun input =>
  (overrideAdder plan.patch).bind fun setter => .done ⟨plan.source,input,pair,setter⟩

theorem setup_eq (plan : Setup) (h : World) :
    effect (setup plan) h = build h plan := by
  rw [setup,Flow.Linear.sequence,declare_eq,build]
  apply continue_eq;rintro ⟨pair,t⟩
  rw [Flow.Linear.sequence,source_eq]
  apply continue_eq;rintro ⟨input,u⟩
  rw [Flow.Linear.sequence,override_eq];rfl

theorem setup_iff {plan : Setup} : Trace (setup plan) h scope u ↔ Built h plan scope u := by
  rw [Trace,trace_iff,setup_eq]
  refine ⟨built,?_⟩
  rintro ⟨_,_,_,_,_,first,second,third,rfl⟩
  exact repack first (repack second (repack third rfl))

end JsProof.Test262.KeyedConstructorComposition

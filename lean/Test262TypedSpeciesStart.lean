import Test262TypedSpeciesEdit

/-!
The four methods reach SpeciesConstructor at different points.
Filter has already visited the input, map has not yet invoked its
callback. The restricted slices select the full current length.
A source subarray(0) passes a third argument only for fixed views.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)

structure Input where
  family : Family
  cells : Column
  deriving Repr, Lean.ToExpr

def Input.base (a : Input) : TypedCallback.Program := ⟨a.family,a.cells,[]⟩
def Input.sample (a : Input) := a.base.sample
def Input.valid (a : Input) := a.sample.check && decide (a.cells.length ≤ 4096)

theorem small {a : Input} (valid : a.valid = true) : a.cells.length ≤ Arrays.maxLength :=
  Nat.le_trans (show a.cells.length ≤ 4096 from
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2) (by decide)

inductive Op where
  | filter (result : Datum)
  | map (result : Datum)
  | slice
  | subarray
  deriving Repr, Lean.ToExpr

def Op.entry : Op → TypedArrayBrands.Entry
  | .filter _ => TypedCallback.entry .filter
  | .map _ => TypedCallback.entry .map
  | .slice => ⟨24,.prototype,"slice",2,.validate⟩
  | .subarray => ⟨27,.prototype,"subarray",2,.slot⟩

theorem found (op : Op) : TypedArrayBrands.resolve .prototype op.entry.key = some op.entry := by
  cases op <;> rfl

def Inherited (l : Layout) (op : Op) :=
  let h := TypedArrayFamily.projection l.kind .prototype (.named op.entry.key)
  let k := TypedArrayProperties.propertyKey (.named op.entry.key)
  ∀ fallback : Calls Unit, Get fallback h (TypedArrayFamily.address .prototype l.kind)
    k target 2 (.normal (.object op.entry.id),h)

theorem lookup (l : Layout) (op : Op) : Inherited l op :=
  (TypedArrayStates.inherited_method (found op) l (.live 0) []).1

def constant (m : Method) (result : Datum) : TypedCallback.Call :=
  ⟨m,none,none,.empty,.give result,.normal,[]⟩

def kept (a : Input) (d : Datum) : Option Column := do
  let c := constant .filter d
  let t ← TypedCallback.execute a.base false c
  let .after xs ← TypedCallback.destination a.base c t | none
  return xs

def request (a : Input) (auto : Bool) : Op → Option Arguments
  | .filter d => do return .size (← kept a d).length
  | .map _ | .slice => some (.size a.cells.length)
  | .subarray => some (.region sourceBuffer 0 (if auto then none else some a.cells.length))

def original (a : Input) (k : Element) (f : Factory) : TypedArrays.Witness :=
  let record := a.sample.record k f
  {record with id:=0,view:={record.view with buffer:=sourceBuffer}}

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : DataViews.Bytes}

theorem length (built : Prepared a.sample k f le mem) :
    (original a k f).length = some a.cells.length := built.length

def Filtered (a : Input) (d : Datum) (k : Element) (f : Factory)
    (le : Bool) (mem : DataViews.Bytes) (xs : Column) :=
  let c := constant .filter d
  let q := TypedCallback.machine a.base false c
  ∃ out, TypedArrays.Callback.Traversal q TypedCallback.initial q.loop.begin 0 out ∧
    TypedCallback.destination a.base c out = some (.after xs) ∧
    (∀ event ∈ out.events, event.index < a.cells.length ∧
      event.slot = .normal (some ((a.sample.snapshot k f le mem).value event.index)))

theorem filtered {d : Datum} {xs : Column} (valid : a.valid = true)
    (built : Prepared a.sample k f le mem) (done : kept a d = some xs) :
    Filtered a d k f le mem xs := by
  obtain ⟨out,run,after⟩ := unpack done
  obtain ⟨dest,output,tail⟩ := unpack after
  cases dest with
  | after values =>
    cases tail
    have visit := (TypedArrays.Callback.checked (q:=TypedCallback.machine a.base false
      (constant .filter d)) (small valid) run).1
    exact ⟨out,visit,output,fun _ seen => TypedCallback.physical (p:=a.base) built visit seen⟩
  | _ => cases tail

inductive Began (a : Input) (k : Element) (f : Factory)
    (le : Bool) (mem : DataViews.Bytes) : Op → Arguments → Prop where
  | filter : Filtered a d k f le mem xs → Began a k f le mem (.filter d) (.size xs.length)
  | map : Began a k f le mem (.map d) (.size a.cells.length)
  | slice : Began a k f le mem .slice (.size a.cells.length)
  | subarray : Began a k f le mem .subarray
      (.region sourceBuffer 0 (original a k f).view.fixed)

theorem began (valid : a.valid = true) (built : Prepared a.sample k f le mem)
    (go : request a (TypedArraySetup.tracks f) op = some args) :
    Began a k f le mem op args := by
  cases op with
  | filter d =>
    obtain ⟨xs,prefixRan,last⟩ := unpack go
    cases last
    exact .filter (filtered valid built prefixRan)
  | map => cases go;exact .map
  | slice => cases go;exact .slice
  | subarray =>
    cases go
    exact .subarray
end JsProof.Test262.TypedSpecies

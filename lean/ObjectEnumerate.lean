import ObjectEnumeratePhase

/-!
ECMA-262 (2025) §§7.3.23, 20.1.2 and 28.1.10. Capture [[OwnPropertyKeys]]
exactly once. Only enumerable projections re-check descriptors. They skip
symbols before that re-check. Values and entries invoke getters at their
turn. Each entry pair is created before moving to the following key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

inductive Kind where
  | keys | values | entries
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | enumerable (kind : Kind)
  | names
  | symbols
  | reflect
  deriving Repr, DecidableEq, Lean.ToExpr

def convert (api : Method) (receiver : Value) : Assign.Plan ObjectId :=
  match api with
  | .reflect =>
    match receiver with
    | .object i => .done i
    | _ => .typeError
  | _ => Assign.toObject receiver

def nameValue : Key → Value
  | .string name => .primitive (.text name)
  | .symbol id => .symbol id

def onlyNames : Key → Option Value
  | .string name => some (.primitive (.text name))
  | .symbol _ => none

def onlySymbols : Key → Option Value
  | .string _ => none
  | .symbol id => some (.symbol id)

def visit (kind : Kind) (i : ObjectId) (k : Key) (more : List Value → Phase)
    (rev : List Value) : Phase :=
  match k with
  | .symbol _ => more rev
  | .string _ =>
    .effects (Assign.ask (.own i k)) fun desc =>
      if desc.any Descriptor.enumerable then
        match kind with
        | .keys => more (nameValue k :: rev)
        | .values => .effects (Assign.ask (.read i k)) fun v => more (v :: rev)
        | .entries => .effects (Assign.ask (.read i k)) fun v =>
            .pair (nameValue k) v fun j => more (.object j :: rev)
      else more rev

def walk (kind : Kind) (i : ObjectId) : List Key → List Value → Phase
  | [] => fun rev => .finish rev.reverse
  | k::ks => visit kind i k (walk kind i ks)

def fromKeys (api : Method) (i : ObjectId) (keys : List Key) : Phase :=
  match api with
  | .names => .finish (keys.filterMap onlyNames)
  | .symbols => .finish (keys.filterMap onlySymbols)
  | .reflect => .finish (keys.map nameValue)
  | .enumerable kind => walk kind i keys []

def collect (api : Method) (i : ObjectId) : Phase :=
  .effects (Assign.ask (.keys i)) (fromKeys api i)

def program (api : Method) (receiver : Value) : Phase :=
  .effects (convert api receiver) (collect api)

variable {S : Type}

def run (ops : Ops S) (h : Heap S) (api : Method) (receiver : Value) :=
  runPhase ops h (program api receiver)

def Enumerates (ops : Ops S) (h : Heap S) (api : Method) (receiver : Value) (out : Trace S) :=
  Executes ops h (program api receiver) out

variable {ops : Ops S} {h : Heap S} {api : Method} {receiver : Value} {a b : Trace S}

theorem run_iff : run ops h api receiver = some a ↔ Enumerates ops h api receiver a :=
  phase_iff

theorem Enumerates.deterministic (left : Enumerates ops h api receiver a)
    (right : Enumerates ops h api receiver b) : a = b := Executes.deterministic left right

theorem object_start (ops : Ops S) (h : Heap S) (api : Method) (i : ObjectId) :
    run ops h api (.object i) = runPhase ops h (collect api i) := by
  have identity (x : Option (Trace S)) : x.map (Trace.prepend []) = x := by
    cases x with
    | none => rfl
    | some out => cases out; rfl
  cases api <;> exact identity _

theorem nullish (ops : Ops S) (h : Heap S) (api : Method) :
    run ops h api .undef = some ⟨.typeError,h,[]⟩ ∧
    run ops h api (.primitive .null) = some ⟨.typeError,h,[]⟩ := by
  cases api <;> exact ⟨rfl,rfl⟩

theorem reflect_primitive (ops : Ops S) (h : Heap S) (d : Datum) (sym : SymbolId) :
    run ops h .reflect (.primitive d) = some ⟨.typeError,h,[]⟩ ∧
    run ops h .reflect (.symbol sym) = some ⟨.typeError,h,[]⟩ := ⟨rfl,rfl⟩
end JsProof.Objects.Enumerate

import Test262ModuleJSONGraph
import Test262CopyHelper

/-!
Resolve each use through its own module scope. References to a
namespace are distinct from the cached value. Reading a default export
does not rerun parsing. Successful object reads must hit a data property
in the current heap, including after a helper has modified it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects
open GeneratorMeta (V Store key num)

inductive Ref where
  | data (v : V)
  | space (owner : String)
  deriving Repr, DecidableEq

def same : Ref → Ref → Bool
  | .data v,.data w => Properties.same v w
  | .space a,.space b => decide (a = b)
  | _,_ => false

theorem same_iff (x y : Ref) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,Properties.same_iff,Ref.data.injEq,
    Ref.space.injEq,decide_eq_true_eq] <;> exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩

structure World where
  heap : Store
  globals : Object := {}
  checks : Nat := 0
  deriving Repr

structure Scope where
  graph : Graph
  program : Program
  param : Option Handler := none

-- Follow the actual export table and only then consult the cache.
def Graph.value (g : Graph) (moduleName : String) : Option V := do
  let .found b ← ModuleLive.lookup g.db moduleName "default" | none
  guard (decide (b.owner = moduleName) && decide (b.localName = "*default*"))
  cached moduleName g.loaded.cache

def Scope.resolve (c : Scope) (x : String) : List Use → Option Ref
  | [] => none
  | u::us => do
    match u.kind with
    | .named "default" k =>
      if x == k then return .data (← c.graph.value u.fromModule.name)
    | .namespaceObject k =>
      if x == k then return .space u.fromModule.name
    | _ => pure ()
    c.resolve x us

def Scope.binding (c : Scope) (x : String) : Option Ref :=
  match c.param with
  | some f => if x == f.param then some (.space f.target) else c.resolve x c.program.imports
  | none => c.resolve x c.program.imports

def dataField (o : Object) (k : Key) : Option V := do
  let .data v .. ← o.own k | none
  return v

def follow (g : Graph) (s : World) : Ref → List Key → Option Ref
  | a,[] => some a
  | .data (.object i),k::ks => do
    let o ← s.heap.node i
    follow g s (.data (← dataField o k)) ks
  | .space owner,k::ks => do
    guard (decide (k = key "default"))
    follow g s (.data (← g.value owner)) ks
  | _,_::_ => none

def Scope.observe (c : Scope) (s : World) (p : Path) : Option Ref := do
  if p.name == "globalThis" then
    let k::ks := p.keys | none
    follow c.graph s (.data (← dataField s.globals k)) ks
  else
    follow c.graph s (← c.binding p.name) p.keys

def Scope.object (c : Scope) (s : World) (p : Path) : Option ObjectId := do
  let .data (.object i) ← c.observe s p | none
  return i

def Scope.eval (c : Scope) (s : World) : Term → Option Ref
  | .data d => some (.data (.primitive d))
  | .intrinsic id => some (.data (.object id))
  | .read p => c.observe s p
  | .prototype p => do
    let o ← s.heap.node (← c.object s p)
    return .data (.object (← o.prototype))
  | .count p => do
    match ← c.observe s p with
    | .space moduleName =>
      let names ← ModuleNamespace.names c.graph.db moduleName
      return .data (num names.length)
    | .data (.object i) =>
      let o ← s.heap.node i
      return .data (num o.properties.length)
    | _ => none

theorem cache_hit {g : Graph} {m v} (h : g.value m = some v) :
    ModuleLive.lookup g.db m "default" = some (.found ⟨m,"*default*"⟩) ∧
    cached m g.loaded.cache = some v := by
  unfold Graph.value at h
  obtain ⟨b,lookup,h⟩ := Assign.bind_some_iff.mp h
  cases b with
  | found a =>
    obtain ⟨_,same,cache⟩ := Assign.bind_some_iff.mp h
    obtain ⟨owner,cell⟩ := Bool.and_eq_true_iff.mp (acceptedGuard same)
    cases a
    cases of_decide_eq_true owner
    cases of_decide_eq_true cell
    exact ⟨lookup,cache⟩
  | _ => contradiction

-- Namespace access and a direct import must share the very same
-- object, including after an intervening heap change.
theorem identity {g : Graph} {m v} (h : g.value m = some v) (s : World) :
    follow g s (.space m) [key "default"] = some (.data v) := by
  rw [follow]
  change (g.value m >>= _) = _
  rw [h]
  rfl

theorem shared {g : Graph} {m v w} (a : g.value m = some v)
    (b : g.value m = some w) : same (.data v) (.data w) = true :=
  (same_iff _ _).mpr (congrArg Ref.data (Option.some.inj (a.symm.trans b)))

theorem field_get {o : Object} {k v} (ok : dataField o k = some v) {h : Store} {i}
    (node : h.node i = some o) (call : Calls Unit) :
    Get call h i k (.object i) 1 (.normal v,h) := by
  unfold dataField at ok
  obtain ⟨d,own,ok⟩ := Assign.bind_some_iff.mp ok
  cases d with
  | data => cases ok; exact ⟨_,.own node own,.data⟩
  | accessor => contradiction

end JsProof.Test262.ModuleJSON

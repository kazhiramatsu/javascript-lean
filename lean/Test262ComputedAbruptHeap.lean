import Test262ComputedAbruptSyntax

/-!
A projected fresh realm. The only reachable inherited methods are
Object.prototype.toString and valueOf. Extra nodes use fresh heap addresses.
No setup body executes while function objects or descriptors are created.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

inductive Callable where
  | builtinToString
  | builtinValueOf
  | closure (code : Body)
  deriving Repr, DecidableEq

structure Scope where
  global : Option (String × JSVal) := none
  methods : List (ObjectId × Callable) := []

def Scope.callable (s : Scope) : JSVal → Option Callable
  | .object id => lookup id s.methods
  | _ => none

def Scope.closed (s : Scope) (obj : ObjectId) (b : Body) : Scope :=
  {s with methods := (obj,.closure b)::s.methods}

abbrev prototype : ObjectId := 2

def plain : Object := {prototype := some prototype}

def intrinsic : Object := {
  properties := [
    (Method.toString.key,.data (.object 0) true false true),
    (Method.valueOf.key,.data (.object 1) true false true)]}

def start : Scope × Store :=
  (⟨none,[(0,.builtinToString),(1,.builtinValueOf)]⟩,
    {Classes.empty with nodes := [{},{},intrinsic]})

def number (n : Nat) : JSVal := .primitive (.number (.ofNat n))

def materialize (s : Scope) (h : Store) (m : Member) : JSVal × Scope × Store :=
  match m with
  | .undef => (.undef,s,h)
  | .null => (.primitive .null,s,h)
  | .number n => (number n,s,h)
  | .object =>
    let (id,after) := h.allocate plain
    (.object id,s,after)
  | .function body =>
    let (id,after) := h.allocate {}
    (.object id,s.closed id body,after)

def install (s : Scope) (h : Store) (o : Object) :
    List (Method × Member) → Object × Scope × Store
  | [] => (o,s,h)
  | (k,m)::xs =>
    let (v,next,after) := materialize s h m
    install next after (o.put k.key (.fresh v)) xs

def prepare : Option Binding → Scope × Store
  | none => start
  | some (.variable x b) =>
    let (v,s,h) := materialize start.1 start.2 (.function b)
    ({s with global := some (x,v)},h)
  | some (.object x nullProto entries) =>
    let (o,s,h) := install start.1 start.2 (if nullProto then {} else plain) entries
    let (id,after) := h.allocate o
    ({s with global := some (x,.object id)},after)

-- Data property Get only. A missing descriptor yields undefined.
-- Unknown identities or unsupported accessors keep the outer none.
def getMethodValue (h : Store) (id : ObjectId) (key : Method) : Option JSVal := do
  match ← Objects.search h id key.key h.nodes.length with
  | none => some .undef
  | some ⟨_,.data v ..⟩ => some v
  | some ⟨_,.accessor ..⟩ => none

theorem descriptor {h : Store} {id k v}
    (known : getMethodValue h id k = some v) :
    (Objects.search h id k.key h.nodes.length = some none ∧ v = .undef) ∨
      ∃ owner w e c, Objects.search h id k.key h.nodes.length =
        some (some ⟨owner,.data v w e c⟩) := by
  rw [getMethodValue] at known
  obtain ⟨hit,found,rest⟩ := splitBind known
  cases hit with
  | none => cases rest; exact .inl ⟨found,rfl⟩
  | some data =>
    obtain ⟨owner,kind⟩ := data
    cases kind with
    | accessor => cases rest
    | data => cases rest; exact .inr ⟨_,_,_,_,found⟩

theorem closure_ready (s : Scope) (h : Store) (b : Body) :
    let (value,next,after) := materialize s h (.function b)
    next.callable value = some (.closure b) ∧ after.node h.nodes.length = some {} := by
  change (if h.nodes.length = h.nodes.length then some (.closure b) else
    lookup h.nodes.length s.methods) = _ ∧ (h.allocate {}).2.node h.nodes.length = _
  exact ⟨ite_eq_left rfl,Heap.node_allocate h {}⟩
end JsProof.Test262.Classes.KeyAbrupt

import Test262LiveSyntax

/-!
ECMA-262 §§9.1.1.5, 16.2.1.7.3.1. The closed linker has already chased
named re-exports to their final local cell. Import creation records a
target location without reading it. A later GetBindingValue sees the
current state, including the target's temporal dead zone.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

inductive Slot where
  | direct (writable : Bool) (value : Option V)
  | indirect (target : Location)
  deriving Repr, DecidableEq

abbrev Env := List (Location × Slot)

def slot (address : Location) : Env → Option Slot
  | [] => none
  | (key,value) :: rest => if address = key then some value else slot address rest

def put (s : Env) (key : Location) (value : Slot) : Env := (key,value) :: s

inductive Completion where
  | value (v : V)
  | raised (error : Runtime.Error)
  deriving Repr, DecidableEq

def localRead (s : Env) (key : Location) : Option Completion := do
  let .direct _ current ← slot key s | none
  match current with
  | none => return .raised .reference
  | some v => return .value v

def get (s : Env) (key : Location) : Option Completion := do
  match ← slot key s with
  | .direct _ _ => localRead s key
  | .indirect target => localRead s target

abbrev Answer := Option (Completion × Env)

def setValue (s : Env) (key : Location) (v : V) : Answer := do
  match ← slot key s with
  | .direct _ none => return (.raised .reference,s)
  | .direct true (some _) => return (.value v,put s key (.direct true (some v)))
  | .direct false (some _) | .indirect _ => return (.raised .typeError,s)

def initializeValue (s : Env) (key : Location) (v : V) : Option Env := do
  let .direct writable none ← slot key s | none
  return put s key (.direct writable (some v))

def initial (key : Location) : Declaration → Slot
  | .variable _ => .direct true (some undef)
  | .lexical immutable _ => .direct (!immutable) none
  | .definition display kind hoisted => .direct true
      (if hoisted then some (.callable key display kind) else none)

theorem default_expression_slot (owner : String) (rhs : Expr) :
    initial ⟨owner,"*default*"⟩ (.defaultExpr rhs) = .direct true none := rfl

theorem definition_slot (key : Location) (display : String) (kind : Callable) (hoisted : Bool) :
    initial key (.definition display kind hoisted) =
      .direct true (if hoisted then some (.callable key display kind) else none) := rfl

def introduce (db : Modules.Table) (owner : String) (s : Env) : Cmd → Option Env
  | .declaration x d =>
    let key : Location := ⟨owner,x⟩
    some (put s key (initial key d))
  | .request r (.namespaceObject x) =>
    some (put s ⟨owner,x⟩ (.direct false (some (.space r.name))))
  | .request r (.named key x) => do
    let .found target ← resolve db r.name key | none
    return put s ⟨owner,x⟩ (.indirect target)
  | _ => some s

def instantiate (db : Modules.Table) (graph : Graph) : Option Env :=
  graph.foldlM (fun s src =>
    let key : Location := ⟨src.name,namespaceKey⟩
    let base := put s key (.direct false (some (.space src.name)))
    src.code.foldlM (introduce db src.name) base) []

theorem here (s : Env) (loc : Location) (v : Slot) : slot loc (put s loc v) = some v := by
  unfold put
  rw [slot,ite_eq_left rfl]

theorem elsewhere (s : Env) {a b : Location} (ne : a ≠ b) (v : Slot) :
    slot a (put s b v) = slot a s := by
  unfold put
  rw [slot,ite_eq_right ne]

theorem reads_owner {s key target} (link : slot key s = some (.indirect target)) :
    get s key = localRead s target := by
  unfold get
  rw [link]
  rfl

theorem immutable_import {s key target} (link : slot key s = some (.indirect target)) (v : V) :
    setValue s key v = some (.raised .typeError,s) := by
  unfold setValue
  rw [link]
  rfl

theorem live_change {s key target old} (link : slot key s = some (.indirect target))
    (source : slot target s = some (.direct true (some old))) (v : V) :
    ∃ after, get s key = some (.value old) ∧ setValue s target v = some (.value v,after) ∧
      get after key = some (.value v) ∧ slot key after = some (.indirect target) := by
  have ne : key ≠ target := by
    intro same
    subst key
    rw [source] at link
    cases link
  let updated := Slot.direct true (some v)
  let after := put s target updated
  have still : slot key after = some (.indirect target) := (elsewhere s ne updated).trans link
  refine ⟨after,?_,?_,?_,still⟩
  · rw [reads_owner link]
    unfold localRead
    rw [source]
    rfl
  · unfold setValue
    rw [source]
    rfl
  · rw [reads_owner still]
    unfold localRead after
    rw [here]
    rfl

theorem before_initialization {s key target writable}
    (link : slot key s = some (.indirect target))
    (source : slot target s = some (.direct writable none)) :
    get s key = some (.raised .reference) := by
  rw [reads_owner link]
  unfold localRead
  rw [source]
  rfl

-- An import acquires its value through the owner. Initialization changes
-- only the owner, even for an internal default name that cannot be spelled.
theorem initialize_import {s key target writable}
    (link : slot key s = some (.indirect target))
    (source : slot target s = some (.direct writable none)) (v replacement : V) :
    ∃ after, get s key = some (.raised .reference) ∧
      initializeValue s target v = some after ∧
      slot target after = some (.direct writable (some v)) ∧
      slot key after = some (.indirect target) ∧
      get after key = some (.value v) ∧
      setValue after key replacement = some (.raised .typeError,after) := by
  have ne : key ≠ target := by
    intro same
    subst key
    rw [source] at link
    cases link
  let value := Slot.direct writable (some v)
  let after := put s target value
  have kept : slot key after = some (.indirect target) := (elsewhere s ne value).trans link
  refine ⟨after,before_initialization link source,?_,here s target value,kept,?_,
    immutable_import kept replacement⟩
  · unfold initializeValue
    rw [source]
    rfl
  · rw [reads_owner kept]
    unfold localRead after
    rw [here]
    rfl

end JsProof.Test262.ModuleLive

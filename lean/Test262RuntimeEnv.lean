import Test262RuntimeSyntax

/-! ECMA-262 (2025) §§6.2.5, 9.1 and 16.1. An empty slot in a
declarative record is different from an absent binding. The global
object and global declarative record are also distinct. Writes to a
global property cannot change a previously resolved reference. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Runtime

structure Slot where
  mutable : Bool
  value : Option Datum
  deriving Repr, DecidableEq

abbrev Frame := List (String × Slot)

def find (x : String) : Frame → Option Slot
  | [] => none
  | (y, v) :: rest => if x = y then some v else find x rest

def update (x : String) (value : Slot) : Frame → Frame
  | [] => [(x, value)]
  | (y, v) :: rest =>
    if x = y then (x, value) :: rest else (y, v) :: update x value rest

theorem find_update (x : String) (s : Slot) (r : Frame) :
    find x (update x s r) = some s := by
  induction r with
  | nil => simp [find, update]
  | cons pair tail ih =>
    obtain ⟨y, v⟩ := pair
    by_cases eq : x = y <;> simp [update, find, eq, ih]

theorem find_other {x y : String} (hne : x ≠ y) (s : Slot) (r : Frame) :
    find x (update y s r) = find x r := by
  induction r with
  | nil => simp [find, update, hne]
  | cons pair tail ih =>
    obtain ⟨z, v⟩ := pair
    by_cases eq : y = z
    · subst z; simp [find, update, hne]
    · simp [find, update, eq, ih]

structure State where
  properties : Frame := []
  lexical : Frame := []
  localFrame : Option Frame := none
  deriving Repr, DecidableEq

-- Exception completion retains the state after the last performed
-- effect. Failure to interpret a step is represented by Option.none.
structure Outcome where
  state : State
  error : Option Error := none
  deriving Repr, DecidableEq

def normal (s : State) : Outcome := ⟨s, none⟩
def abrupt (s : State) (e : Error) : Outcome := ⟨s, some e⟩

def initialSlot : Kind → Slot
  | .variable => ⟨true, some .undef⟩
  | .functionDecl => ⟨true, some .opaqueObject⟩
  | .resource | .constant => ⟨false, none⟩
  | .lexical | .classDecl => ⟨true, none⟩

def allocate : List Binding → Frame
  | [] => []
  | b :: bs => (b.name, initialSlot b.kind) :: allocate bs

def instantiate (decls : List Binding) : Outcome :=
  if hasBinding (fun b => b.kind != .variable && restricted b.name) decls then
    abrupt {} .syntaxError
  else
    normal {
      properties := allocate (decls.filter (fun b => b.kind == .variable))
      lexical := allocate (decls.filter (fun b => b.kind != .variable))
    }

inductive Base where
  | unresolvable | inner | globalLexical | globalObject
  deriving Repr, DecidableEq

def resolve (s : State) (x : String) : Base :=
  if (s.localFrame.bind (find x)).isSome then .inner
  else if (find x s.lexical).isSome then .globalLexical
  else if (find x s.properties).isSome then .globalObject
  else .unresolvable

def locate (s : State) (base : Base) (x : String) : Option Slot :=
  match base with
  | .unresolvable => none
  | .inner => s.localFrame.bind (find x)
  | .globalLexical => find x s.lexical
  | .globalObject => find x s.properties

def replace (s : State) (base : Base) (x : String) (v : Slot) : Option State :=
  match base with
  | .unresolvable => none
  | .inner => do return { s with localFrame := some (update x v (← s.localFrame)) }
  | .globalLexical => some { s with lexical := update x v s.lexical }
  | .globalObject => some { s with properties := update x v s.properties }

def writeGlobal (s : State) (x : String) (v : Datum) : State :=
  { s with properties := update x ⟨true, some v⟩ s.properties }

def get (s : State) (x : String) : Except Error Datum :=
  match locate s (resolve s x) x with
  | some ⟨_, some v⟩ => .ok v
  | _ => .error .reference

def put (strict : Bool) (s : State) (base : Base) (x : String) (v : Datum) :
    Option Outcome := do
  if base == .unresolvable then
    if strict then return abrupt s .reference
    return normal (writeGlobal s x v)
  let slot ← locate s base x
  if slot.value.isNone then return abrupt s .reference
  if !slot.mutable then return abrupt s .typeError
  return normal (← replace s base x { slot with value := some v })

def initializeSlot (s : State) (b : Binding) (v : Datum) : Option Outcome := do
  let base := resolve s b.name
  if b.kind == .variable then return ← put false s base b.name v
  let slot ← locate s base b.name
  guard slot.value.isNone
  -- Nullish synchronous resources require no disposal method.
  guard (b.kind != .resource || v == .null || v == .undef)
  return normal (← replace s base b.name { slot with value := some v })

theorem inner_tdz {s : State} {x : String} {mutable : Bool}
    (h : s.localFrame.bind (find x) = some ⟨mutable, none⟩) :
    resolve s x = .inner ∧ get s x = .error .reference := by
  simp [resolve, get, locate, h]

theorem lexical_tdz {s : State} {x : String} {mutable : Bool}
    (outer : s.localFrame = none) (h : find x s.lexical = some ⟨mutable, none⟩) :
    resolve s x = .globalLexical ∧ get s x = .error .reference := by
  simp [resolve, get, locate, h, outer]

theorem protected_global {bs : List Binding} {b : Binding} (mem : b ∈ bs)
    (lexical : b.kind ≠ .variable) (protectedName : restricted b.name = true) :
    instantiate bs = abrupt {} .syntaxError := by
  have test : hasBinding (fun b => b.kind != .variable && restricted b.name) bs = true := by
    exact hasBinding_of_mem mem (by simp [lexical, protectedName])
  simp [instantiate, test]

theorem global_write (s : State) (x : String) (v : Datum) :
    find x (writeGlobal s x v).properties = some ⟨true, some v⟩ :=
  find_update _ _ _

theorem global_frame (s : State) (v : Datum) {x y : String} (hne : x ≠ y) :
    find x (writeGlobal s y v).properties = find x s.properties ∧
    (writeGlobal s y v).lexical = s.lexical ∧ (writeGlobal s y v).localFrame = s.localFrame :=
  ⟨find_other hne _ _, rfl, rfl⟩

theorem resolves_after_write {s : State} {x : String} (h : resolve s x = .unresolvable)
    (v : Datum) : resolve (writeGlobal s x v) x = .globalObject := by
  unfold resolve at h ⊢
  split at h
  · cases h
  · rename_i outside
    split at h
    · cases h
    · rename_i global
      simp only [writeGlobal, outside, global, find_update]
      simp

theorem saved_reference {s : State} {x : String} (h : resolve s x = .unresolvable)
    (v : Datum) :
    put true (writeGlobal s x v) (resolve s x) x v = some (abrupt (writeGlobal s x v) .reference) := by
  rw [h]
  rfl

end JsProof.Test262.Runtime

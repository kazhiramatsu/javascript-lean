import Test262ComputedInstall

/-!
Observation of public properties, bare assignments and the optional outer var.
Resolution and writes use the class object heap.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

def applyAccess (h : Store) (target : ObjectId) (key : Key) :
    Access → Option (Outcome Memory Objects.Value)
  | .get => Objects.get calls h target key (.object target) h.nodes.length
  | .assign v =>
    strictSet calls h target key (.primitive v.datum) (.object target) h.nodes.length
  | .invoke => do
    let (.normal (.object id),next) ←
      Objects.get calls h target key (.object target) h.nodes.length | none
    return calls id (.object target) [] next

def prototypeKey : Key := .string ((bytes "prototype").map Char.toNat)

def linked (h : Store) (cls : Installed) : Option ObjectId :=
  if search h cls.ctor prototypeKey h.nodes.length =
      some (some ⟨cls.ctor,.data (.object cls.proto) false false false⟩) then
    some cls.proto
  else none

def Receiver.resolve (h : Store) : Receiver → Option ObjectId
  | .binding name => bound h name
  | .prototype name => (lookup name h.extra.classes).bind (linked h)

/-- Reading C.prototype retrieves the registered prototype via a fixed own
    data descriptor. Resolution executes no user code and leaves h intact. -/
theorem prototype_receiver {h : Store} {name : String} {target : ObjectId}
    (found : Receiver.resolve h (.prototype name) = some target) :
    ∃ cls, lookup name h.extra.classes = some cls ∧ cls.proto = target ∧
      Objects.get calls h cls.ctor prototypeKey (.object cls.ctor) h.nodes.length =
        some (.normal (.object target),h) := by
  rw [Receiver.resolve] at found
  cases layout : lookup name h.extra.classes with
  | none => rw [layout] at found; cases found
  | some cls =>
    rw [layout] at found
    change linked h cls = some target at found
    rw [linked] at found
    split at found
    · rename_i data
      cases found
      refine ⟨cls,rfl,rfl,?_⟩
      rw [Objects.get,data]
      rfl
    · cases found

/-- The expressions admitted as assignment RHSs are primitive literals.
    They have no effects between evaluating the index and ToPropertyKey. -/
def observe (s : State) : Actual → Option (Datum × State)
  | .binding name => do
    if s.global = .cell name then return (s.heap.extra.cell,s)
    let v ← s.global.read name
    return (v.datum,s)
  | .access name expr viaString op => do
    let receiver ← name.resolve s.heap
    let (v,next) ← expr.eval s.global
    let key ← referenceKey v viaString
    let (.normal (.primitive actual),after) ← applyAccess s.heap receiver key op | none
    return (actual,⟨next,after⟩)

theorem explicit_key_same (s : State) (name : Receiver) (expr : Expression) (op : Access) :
    observe s (.access name expr true op) = observe s (.access name expr false op) := by
  rfl


def Assignment.actual (a : Assignment) : Actual :=
  .access a.target a.key a.viaString (.assign a.rhs)

def sample (s : State) (a : Assertion) : Option (Datum × State) :=
  match a.before with
  | none => observe s a.actual
  | some write => do
    let (_,after) ← observe s write.actual
    observe after a.actual

theorem after_write {s : State} {a : Assertion} {write : Assignment} {value next} (present : a.before = some write)
    (ok : sample s a = some (value,next)) :
    ∃ rhs after, observe s write.actual = some (rhs,after) ∧
      observe after a.actual = some (value,next) := by
  rw [sample,present] at ok
  change (do let (_,after) ← observe s write.actual; observe after a.actual) =
    some (value,next) at ok
  cases assigned : observe s write.actual with
  | none => rw [assigned] at ok; cases ok
  | some pair =>
    obtain ⟨rhs,after⟩ := pair
    rw [assigned] at ok
    exact ⟨rhs,after,rfl,ok⟩

theorem read_saved (h : Store) (name : String) (v : Datum) :
    observe ⟨.cell name,saved h v⟩ (.binding name) =
      some (v,⟨.cell name,saved h v⟩) := by
  simp only [observe,ite_true]
  rfl

/-- A write statement followed by a read of the captured variable
    observes exactly the setter argument. The proof allows inherited
    setters as well as own setters. -/
theorem sample_written {h : Store} (name : String) (write : Assignment) (expected : Prim)
    (message : Option Text) {key : Key} {v : Prim} {receiver owner id home : ObjectId}
    {getter : Option ObjectId} {enumerable configurable : Bool}
    (base : write.target.resolve h = some receiver)
    (evaluate : write.key.eval (.cell name) = some (v,.cell name))
    (convert : referenceKey v write.viaString = some key)
    (resolved : search h receiver key h.nodes.length =
      some (some ⟨owner,.accessor getter (some id) enumerable configurable⟩))
    (closure : lookup id h.extra.functions = some ⟨home,captureBody⟩) :
    sample ⟨.cell name,h⟩ ⟨.binding name,expected,message,some write⟩ =
      some (write.rhs.datum,⟨.cell name,saved h write.rhs.datum⟩) := by
  have sent := capturing_set (receiver := receiver) write.rhs.datum resolved closure
  have stored : observe ⟨.cell name,h⟩ write.actual =
      some (write.rhs.datum,⟨.cell name,saved h write.rhs.datum⟩) := by
    rw [Assignment.actual,observe]
    change (do
      let r ← write.target.resolve h
      let (keyValue,g) ← write.key.eval (.cell name)
      let k ← referenceKey keyValue write.viaString
      let (.normal (.primitive actual),after) ← applyAccess h r k (.assign write.rhs) | none
      return (actual,State.mk g after)) = _
    rw [base]
    change (do
      let (keyValue,g) ← write.key.eval (.cell name)
      let k ← referenceKey keyValue write.viaString
      let (.normal (.primitive actual),after) ← applyAccess h receiver k (.assign write.rhs) | none
      return (actual,State.mk g after)) = _
    rw [evaluate]
    change (do
      let k ← referenceKey v write.viaString
      let (.normal (.primitive actual),after) ← applyAccess h receiver k (.assign write.rhs) | none
      return (actual,State.mk (.cell name) after)) = _
    rw [convert]
    change (do
      let (.normal (.primitive actual),after) ← applyAccess h receiver key (.assign write.rhs) | none
      return (actual,State.mk (.cell name) after)) = _
    rw [applyAccess,sent]
    rfl
  change (do
    let (_,after) ← observe ⟨.cell name,h⟩ write.actual
    observe after (.binding name)) = _
  rw [stored]
  exact read_saved _ _ _

end JsProof.Test262.Classes.WithComputed

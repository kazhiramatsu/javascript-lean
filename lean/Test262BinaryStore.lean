import Test262BinaryCalls

/-!
Assignments evaluate the base once and write to that identity in the
heap produced by the RHS. On data-only paths every possible accessor
implementation yields the same result. A lookup hitting an accessor is
outside this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def reference (h : World) (name : String) : Step :=
  match lookup h name with
  | some v => done h v
  | none => fail h .referenceError

def readData (h : World) (i : ObjectId) (k : Key) : Option V := do
  match ← Objects.search h i k h.nodes.length with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

def dataSet (h : World) (i : ObjectId) (k : Key) (v : V) :
    Option (Outcome State Bool) := do
  match ← Objects.search h i k h.nodes.length with
  | none | some ⟨_,.data _ true ..⟩ => Objects.writeData h k v (.object i)
  | some ⟨_,.data _ false ..⟩ => return (.normal false,h)
  | _ => none

theorem data_get (found : readData h i k = some v) (call : Objects.Calls State) :
    Objects.Get call h i k (.object i) h.nodes.length (.normal v,h) := by
  apply Objects.get_iff.mpr
  unfold Objects.get
  unfold readData at found
  cases s : Objects.search h i k h.nodes.length <;> rw [s] at found
  · cases found
  case some hit =>
    cases hit with
    | none => cases found; rfl
    | some f =>
      obtain ⟨owner,d⟩ := f
      cases d <;> cases found
      rfl

theorem data_set (wrote : dataSet h i k v = some out) (call : Objects.Calls State) :
    Objects.Set call h i k v (.object i) h.nodes.length out := by
  apply Objects.set_iff.mpr
  unfold Objects.set
  unfold dataSet at wrote
  cases s : Objects.search h i k h.nodes.length <;> rw [s] at wrote
  · cases wrote
  case some hit =>
    cases hit with
    | none => exact wrote
    | some f =>
      obtain ⟨owner,d⟩ := f
      cases d with
      | accessor => cases wrote
      | data _ writable _ _ => cases writable <;> exact wrote

def getField (field : String) (base : V) (h : World) : Step := do
  let .object i := base | none
  done h (← readData h i (key field))

def writeField (strict : Bool) (i : ObjectId) (field : String) (v : V) (h : World) : Step := do
  let (.normal ok,t) ← dataSet h i (key field) v | none
  if strict && !ok then fail t .typeError else done t v

def assignField (strict : Bool) (field : String) (rhs : World → Step) (base : V) (h : World) : Step :=
  match base with
  | .object i => forward (rhs h) (writeField strict i field)
  | _ => none

theorem captured (eq : rhs h = some (.ok v,t)) :
    assignField s field rhs (.object i) h = writeField s i field v t := by
  rw [assignField,eq]
  rfl

theorem failed_rhs (eq : rhs h = some (.error e,t)) :
    assignField s field rhs (.object i) h = fail t e := by
  rw [assignField,eq]
  rfl

end JsProof.Test262.BinaryScript

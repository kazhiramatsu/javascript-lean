import Test262ParameterScopeSyntax

/-!
A closure retains environment identities. Name resolution walks these
identities at invocation and uses the current cells. A present but
uninitialized cell hides its outer namesake. Each Script has one activation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

inductive Region where
  | global | parameter | variable
  deriving Repr, DecidableEq

abbrev Chain := List Region

def globals : Chain := [.global]
def parameters : Chain := .parameter :: globals
def variables : Chain := .variable :: parameters

structure Closure where
  outer : Chain
  name : String
  deriving Repr

inductive Cell where
  | value (v : Datum)
  | function (f : Closure)
  deriving Repr

abbrev Frame := List (String × Option Cell)

structure Store where
  global : Frame := []
  parameter : Frame := []
  vars : Frame := []
  deriving Repr

def Store.frame (s : Store) : Region → Frame
  | .global => s.global
  | .parameter => s.parameter
  | .variable => s.vars

def Store.slot (s : Store) (r : Region) (x : String) := Defaults.lookup x (s.frame r)

def Store.put (s : Store) (r : Region) (x : String) (v : Option Cell) : Store :=
  let updated := (x,v) :: s.frame r
  match r with
  | .global => {s with global := updated}
  | .parameter => {s with parameter := updated}
  | .variable => {s with vars := updated}

def Store.resolve (s : Store) (x : String) : Chain → Option Region
  | [] => none
  | r :: parents => if (s.slot r x).isSome then some r else s.resolve x parents

def Store.read (s : Store) (x : String) (chain : Chain) : Option Cell := do
  let r ← s.resolve x chain
  let v ← s.slot r x
  v

def Store.assign (s : Store) (x : String) (chain : Chain) (value : Cell) : Option Store := do
  let r ← s.resolve x chain
  let some _ ← s.slot r x | none
  return s.put r x (some value)

def Closure.invoke (f : Closure) (s : Store) : Option Datum := do
  let .value v ← s.read f.name f.outer | none
  return v

inductive Resolves (s : Store) (x : String) : Chain → Region → Prop where
  | here : s.slot r x = some cell → Resolves s x (r::parents) r
  | parent : s.slot r x = none → Resolves s x parents hit → Resolves s x (r::parents) hit

theorem resolve_iff {s x chain r} : Store.resolve s x chain = some r ↔ Resolves s x chain r := by
  induction chain with
  | nil => constructor <;> intro bad <;> cases bad
  | cons first rest ih =>
    rw [Store.resolve]
    cases live : s.slot first x with
    | none =>
      change s.resolve x rest = some r ↔ _
      constructor
      · intro ok; exact .parent live (ih.mp ok)
      · intro ok
        cases ok with
        | here found => rw [live] at found; cases found
        | parent _ step => exact ih.mpr step
    | some cell =>
      change some first = some r ↔ _
      constructor
      · intro same; cases same; exact .here live
      · intro ok
        cases ok with
        | here => rfl
        | parent missing => rw [live] at missing; cases missing

theorem Store.put_here (s : Store) (r : Region) (x : String) (cell : Option Cell) :
    (s.put r x cell).slot r x = some cell := by
  have frame : (s.put r x cell).frame r = (x,cell) :: s.frame r := by cases r <;> rfl
  rw [slot,frame,Defaults.lookup,ite_eq_left rfl]

theorem Store.put_elsewhere (s : Store) {r q : Region} (different : q ≠ r)
    (x y : String) (cell : Option Cell) :
    (s.put r x cell).slot q y = s.slot q y := by
  cases r <;> cases q <;> first | rfl | exact False.elim (different rfl)

theorem Store.put_distinct (s : Store) (r : Region) {x y : String} (different : y ≠ x)
    (cell : Option Cell) : (s.put r x cell).slot r y = s.slot r y := by
  have frame : (s.put r x cell).frame r = (x,cell) :: s.frame r := by cases r <;> rfl
  rw [slot,frame,Defaults.lookup,ite_eq_right different]
  rfl

theorem read_iff {s x chain v} : Store.read s x chain = some v ↔
    ∃ r, Resolves s x chain r ∧ s.slot r x = some (some v) := by
  rw [Store.read]
  constructor
  · intro ok
    obtain ⟨r,whereAt,ok⟩ := Defaults.splitBind ok
    obtain ⟨cell,slot,ok⟩ := Defaults.splitBind ok
    change cell = some v at ok
    cases ok
    exact ⟨r,resolve_iff.mp whereAt,slot⟩
  · rintro ⟨r,path,hit⟩
    rw [resolve_iff.mpr path]
    change (s.slot r x >>= fun v => v) = some v
    rw [hit]; rfl

theorem tdz {s : Store} {x r} (uninit : s.slot r x = some none) (parents : Chain) :
    s.read x (r :: parents) = none := by
  rw [Store.read,Store.resolve,uninit]
  change (s.slot r x >>= fun v => v) = none
  rw [uninit]; rfl
end JsProof.Test262.ParameterScope

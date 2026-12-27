import Test262ParameterScopeEnvironment

/-!
A stored closure reads a cell at invocation. Its body reference is not
resolved when the function expression is created. Rebinding outer state
therefore affects a saved parameter probe even after the call has ended.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def Capture.cell (capture : Capture) (chain : Chain) : Cell :=
  .function ⟨chain,capture.reference⟩

def Capture.save (capture : Capture) (s : Store) (chain : Chain) : Option Store :=
  s.assign capture.destination chain (capture.cell chain)

theorem assigned {s x chain value after}
    (ok : Store.assign s x chain value = some after) :
    ∃ r old, Resolves s x chain r ∧ s.slot r x = some (some old) ∧
      after = s.put r x (some value) := by
  rw [Store.assign] at ok
  obtain ⟨r,whereAt,ok⟩ := Defaults.splitBind ok
  obtain ⟨cell,hit,ok⟩ := Defaults.splitBind ok
  cases cell with
  | none => cases ok
  | some old => cases ok; exact ⟨r,old,resolve_iff.mp whereAt,hit,rfl⟩

theorem invoked_iff {closure : Closure} {s v} : closure.invoke s = some v ↔
    ∃ r, Resolves s closure.name closure.outer r ∧
      s.slot r closure.name = some (some (.value v)) := by
  rw [Closure.invoke]
  constructor
  · intro ok
    obtain ⟨returned,read,ok⟩ := Defaults.splitBind ok
    cases returned with
    | value val => cases ok; exact read_iff.mp read
    | function => cases ok
  · intro hit
    rw [read_iff.mpr hit]
    rfl

theorem saved {capture : Capture} {s chain next}
    (ok : capture.save s chain = some next) :
    ∃ r, Resolves s capture.destination chain r ∧
      next.slot r capture.destination = some (some (.function ⟨chain,capture.reference⟩)) := by
  obtain ⟨r,_,found,_,rfl⟩ := assigned ok
  exact ⟨r,found,Store.put_here ..⟩

/-- Same identifier, different environments, arbitrary current store and values.
Both probes may already exist when the two writes occur. -/
theorem separated (s : Store) (x : String) (inner late : Datum)
    (unbound : s.slot .parameter x = none) :
    let next := (s.put .variable x (some (.value inner))).put .global x (some (.value late))
    (Closure.mk parameters x).invoke next = some late ∧
    (Closure.mk variables x).invoke next = some inner := by
  let next := (s.put .variable x (some (.value inner))).put .global x (some (.value late))
  have outer : next.slot .global x = some (some (.value late)) := Store.put_here ..
  have param : next.slot .parameter x = none :=
    (Store.put_elsewhere _ (by decide : Region.parameter ≠ Region.global) _ _ _).trans
      ((s.put_elsewhere (by decide : Region.parameter ≠ Region.variable) _ _ _).trans unbound)
  have body : next.slot .variable x = some (some (.value inner)) :=
    (Store.put_elsewhere _ (by decide : Region.variable ≠ Region.global) _ _ _).trans
      (Store.put_here ..)
  exact ⟨invoked_iff.mpr ⟨_,.parent param (.here outer),outer⟩,
    invoked_iff.mpr ⟨_,.here body,body⟩⟩

/-- The parameter and body share a spelling. A parameter probe still reads
the parameter after the body-local variable is initialized. -/
theorem copied_binding (s : Store) (x : String) (supplied inner : Datum) :
    let next := (s.put .parameter x (some (.value supplied))).put .variable x (some (.value inner))
    (Closure.mk parameters x).invoke next = some supplied ∧
    (Closure.mk variables x).invoke next = some inner := by
  let next := (s.put .parameter x (some (.value supplied))).put .variable x (some (.value inner))
  have param : next.slot .parameter x = some (some (.value supplied)) :=
    (Store.put_elsewhere _ (by decide : Region.parameter ≠ Region.variable) _ _ _).trans
      (Store.put_here ..)
  have body : next.slot .variable x = some (some (.value inner)) := Store.put_here ..
  exact ⟨invoked_iff.mpr ⟨_,.here param,param⟩,invoked_iff.mpr ⟨_,.here body,body⟩⟩
end JsProof.Test262.ParameterScope

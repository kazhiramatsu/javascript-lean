import Test262ThisCreatedCalls
import Test262FunctionNewConstruct

/-!
The ordinary constructor case keeps the generic prototype read, allocation and body call in that order. The receiver is an object in either language mode. Construction is fresh even when it follows a getter that changes heap state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisCreated
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)
open Values (Text)
open ThisNest (Form Closure)

open FunctionNew
open Objects (ObjectId)

def returning (mode : Bool) : Base.Body DescriptorScripts.State :=
  fun i h => dispatch mode h (.object i) .plain

theorem bound (mode : Bool) (i : ObjectId) (h : Store) :
    returning mode i h = some (.normal (.object i),h) :=
  ThisForward.object .plain h i mode

theorem enters {h t : Store} {fuel fallback fn call proto}
    (read : Objects.Get call h fn (key "prototype") (.object fn) fuel (.normal proto,t))
    (mode : Bool) (built : t.allocate (Base.fresh fallback proto) = (i,u)) :
    Base.construct call (returning mode) fallback fn fuel h = some (.normal (.object i),u) ∧
    t.node i = none ∧ u.node i = some (Base.fresh fallback proto) ∧
      ∀ j o, t.node j = some o → u.node j = some o :=
  ⟨Base.construct_iff.mpr (Base.returned_object read built (bound mode i u)),Base.entered_at built⟩

theorem distinct {t : Store} {fallback proto}
    (built : t.allocate (Base.fresh fallback proto) = (i,u))
    (old : t.node j = some o) : i ≠ j := by
  intro eq
  cases eq
  rw [(Base.entered_at built).1] at old
  cases old

/-- A writable non-enumerable non-configurable prototype property
and the reverse constructor link. The body is supplied separately by
returning. The frame never dereferences a property of the function
other than its ordinary prototype property. -/
def installed : Store := (DescriptorScripts.closure initial .opaqueFunction).2

def fn : ObjectId := 22
def proto : V := .object 21
def receiver := Base.fresh 0 proto
def next (h : Store) := (h.allocate receiver).2

theorem installed_function :
    DescriptorScripts.closure initial .opaqueFunction = (.normal (.object fn),installed) ∧
      DescriptorScripts.functionAt installed fn = some .opaqueFunction := ⟨rfl,rfl⟩

def Ready (h : Store) :=
  Objects.Get DescriptorScripts.invoke h fn (key "prototype") (.object fn) 1 (.normal proto,h)

theorem ready : Ready installed := Objects.get_iff.mpr rfl

theorem again : Ready (next installed) := Objects.get_iff.mpr rfl

def create (mode : Bool) :=
  Base.construct DescriptorScripts.invoke (returning mode) 0 fn 1

theorem create_exact (h : Store) (ok : Ready h) (mode : Bool) :
    create mode h = some (.normal (.object h.nodes.length),next h) :=
  (enters (fallback := 0) ok mode rfl).1

theorem two_fresh (mode : Bool) :
    create mode installed = some (.normal (.object 23),next installed) ∧
    create mode (next installed) = some (.normal (.object 24),next (next installed)) ∧
    (next (next installed)).node 23 = some receiver ∧
    (next (next installed)).node 24 = some receiver ∧
    (23 : Nat) ≠ 24 :=
  ⟨create_exact _ ready mode,create_exact _ again mode,rfl,rfl,by decide⟩

end JsProof.Test262.ThisCreated

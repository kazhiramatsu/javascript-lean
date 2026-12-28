import Test262TypedCtorNewPrepare

/-!
Heap lookup for inherited length and buffer uses the freshly made
typed receiver. Every observed element must follow from the bytes in
that receiver, independently of byte order. The shape assertion also
requires the constructor and prototype observations on the same id.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)
open TypedArrayStates (inherited_getter)
open DataViews (Bytes)

def Access (l : Layout) (n : Nat) (g : Getter) (v : V) :=
  let h := TypedArrayFamily.projection l.kind .prototype g.key
  let field := TypedArrayProperties.propertyKey g.key
  ∀ call : Calls Unit, Get (TypedArrayInstances.dispatch (l.store (.live n)) call)
    h (TypedArrayFamily.address .prototype l.kind) field target 2 (.normal v,h)

theorem lengths (l : Layout) (n : Nat) :
    Access l n .length (number ((l.record (.live n)).length.getD 0)) ∧
    Access l n .buffer (.object bufferId) := by
  have len : enter (l.store (.live n)) target [] Getter.length.entry.route =
      some (.returned (number ((l.record (.live n)).length.getD 0))) := rfl
  have buf : enter (l.store (.live n)) target [] Getter.buffer.entry.route =
      some (.returned (.object bufferId)) := rfl
  exact ⟨inherited_getter (g:=.length) len,inherited_getter (g:=.buffer) buf⟩

def Contents (a : Snapshot) (column : Column) : Prop :=
  a.record.length = some column.length ∧
  ∀ i x, atIndex column i = some x → a.value i = .primitive x

variable {x : Source} {e : Element} {f : Factory} {le : Bool} {mem : Bytes}

theorem Made.columns (ready : Made x e f le mem) :
    Contents ((x.sample e).snapshot e f le mem) (x.cells e) :=
  ⟨ready.physical.length,fun i _ h => ready.physical.liveValue rfl i h⟩

theorem Made.getters (ready : Made x e f le mem) :
    let q := (x.sample e).request
    Access (q.layout e f) (q.capacity e) .length (number (x.countOf e)) ∧
    Access (q.layout e f) (q.capacity e) .buffer (.object bufferId) := by
  let q := (x.sample e).request
  have size : ((q.layout e f).record (.live (q.capacity e))).length = some (x.countOf e) :=
    ready.physical.length.trans (congrArg some (x.length e))
  have result := lengths (q.layout e f) (q.capacity e)
  rw [size] at result
  exact result

def agrees (e : Element) (x : Source) : Post → Bool
  | .extensible => true
  | .items vs => decide (x.cells e = vs)
  | .shape n aliases vs =>
    (decide (x.countOf e = n) && (!aliases || x.aliases)) &&
    match vs with
    | none => true
    | some xs => decide (x.cells e = xs)

def Holds (x : Source) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) : Post → Prop
  | .extensible => Integrity.ordinary.extensible (view e) targetId = some (.normal true,view e)
  | .items xs => Contents ((x.sample e).snapshot e f le mem) xs
  | .shape n aliases vs =>
    let q := (x.sample e).request
    Access (q.layout e f) (q.capacity e) .length (number n) ∧
    Projected e ((x.sample e).snapshot e f le mem) ∧
    (aliases = true → x.aliases = true ∧
      Access (q.layout e f) (q.capacity e) .buffer (.object bufferId)) ∧
    ∀ xs, vs = some xs → Contents ((x.sample e).snapshot e f le mem) xs

theorem matchesPost {post : Post} (ready : Made x e f le mem) (checked : agrees e x post = true) :
    Holds x e f le mem post := by
  cases post with
  | extensible => exact ready.ordinary.2.1
  | items xs =>
    have same : x.cells e = xs := of_decide_eq_true checked
    cases same
    exact ready.columns
  | shape n aliases vs =>
    rw [agrees.eq_def,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨rfl,aliasesChecked⟩,values⟩ := checked
    exact ⟨ready.getters.1,ready.ordinary,(fun eq => by
      rw [eq] at aliasesChecked
      exact ⟨aliasesChecked,ready.getters.2⟩),(fun xs eq => by
      subst vs
      have same : x.cells e = xs := of_decide_eq_true values
      cases same
      exact ready.columns)⟩
end JsProof.Test262.TypedCtorNew

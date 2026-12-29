import Test262TypedRABResultMachine

/-!
Ground every visit in the live backing bytes. For map, the final inner
loop observes actual destination reads at every source index. For filter
it observes the selected elements through the helper's Number projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Handler)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (State Memory initial project sink value validated Creates creates Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayIndex (Filled exactCell)
open TypedArrays.Callback (checked visited)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open IteratorStable (numbers)

def Equality (op : Operation) (n : Nat) (xs : Column) (t : Trail State) : Prop :=
  match op with
  | .mapping => (inputs t).length = n ∧ (result t).length = n ∧ numbers (inputs t) = some xs ∧
      ∀ i d, ByteConversions.atIndex (inputs t) i = some d →
        ∃ y, IteratorStable.increment d = some y ∧ ByteConversions.atIndex (result t) i = some y
  | .filtering => (result t).length ≤ n ∧ numbers (result t) = some xs

structure Reads (op : Operation) (r : Region) (s : Buffer) (e : Element)
    (le : Bool) (b : Block) (n : Nat) (xs : Column) (t : Trail State) : Prop where
  captured : (r.record e b).length = some n
  validation : validated (r.record e b) = .normal (r.record e b)
  visits : let p := plan op r s (format e).big n
           Traversal p initial p.loop.begin 0 t
  positions : ∀ ev ∈ t.events, let p := plan op r s (format e).big n
    ∃ i step x, i < n ∧ concrete r e le b i = some x ∧ ev = p.event step i x
  count : t.events.length = n
  target : t.result = .normal (.object sink)
  scalars : (result t).all (cell (format e).big) = true
  checks : Equality op n xs t

structure StoredResult (op : Operation) (e : Element) (le : Bool) (t : Trail State) : Prop where
  conversion : Convertible (format e).big (result t)
  stored : ∃ h, let dst := fresh e (result t).length
    Filled dst le 0 (result t) zeros h ∧
    (∀ i x, ByteConversions.atIndex (result t) i = some x →
      (Snapshot.mk dst le h).value i = .primitive x) ∧
    (op = .mapping → ∀ i d, ByteConversions.atIndex (inputs t) i = some d →
      ∃ y, IteratorStable.increment d = some y ∧ (Snapshot.mk dst le h).value i = .primitive y)

inductive Order (e : Element) (le : Bool) (r : Region) (s : Buffer) (b : Block)
    (n : Nat) (xs : Column) (derived : Bool) (t : Trail State) :
    Operation → List ArrayCallback.Event → List ArrayCallback.Event → Prop
  | mapping (first : Creates (r.record e b) n derived)
      (steps : Reads .mapping r s e le b n xs t)
      (target : StoredResult .mapping e le t) : Order e le r s b n xs derived t .mapping [] t.events
  | filtering (steps : Reads .filtering r s e le b n xs t)
      (after : Creates (r.record e b) (result t).length derived)
      (target : StoredResult .filtering e le t) : Order e le r s b n xs derived t .filtering t.events []

variable {op : Operation} {r : Region} {s : Buffer} {e : Element} {le : Bool}
  {b : Block} {n : Nat} {xs : Column} {t : Trail State}

theorem equality (ok : agrees op n xs t = true) : Equality op n xs t := by
  cases op with
  | filtering =>
    rw [Equality]
    exact of_decide_eq_true ok
  | mapping =>
    obtain ⟨observed,entries⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨input,output,expected⟩ := of_decide_eq_true observed
    exact ⟨input,output,expected,fun _ _ hit => mapped_read entries hit⟩

theorem traversed (image : Image e le s b) (size : r.length s.size = some n)
    (ok : ((plan op r s (format e).big n).run initial).any (post op (format e).big n xs) = true) :
    ∃ t, Reads op r s e le b n xs t := by
  let p := plan op r s (format e).big n
  have limit : p.length ≤ Arrays.maxLength :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (IteratorResize.room size))
      (Nat.le_trans image.bound (by decide))
  change (p.run initial).any _ = true at ok
  cases run : p.run initial with
  | none => rw [run] at ok;cases ok
  | some z =>
    rw [run] at ok
    change post op (format e).big n xs z = true at ok
    obtain ⟨success,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨target,visits⟩ := of_decide_eq_true success
    obtain ⟨scalars,check⟩ := Bool.and_eq_true_iff.mp tail
    have trace := (checked limit run).1
    have captured : (r.record e b).length = some n := (IteratorResize.measured image).trans size
    refine ⟨z,captured,TypedSpeciesDefault.valid_result captured,trace,?_,visits,target,
      scalars,equality check⟩
    intro event mem
    obtain ⟨_,pos,step,x,hit,get,eq⟩ := visited trace mem
    exact ⟨p.index pos,step,x,TypedArrays.Callback.in_bounds (q:=p) hit,
      Eq.trans (projected image _ _) get,eq⟩

theorem written (steps : Reads op r s e le b n xs t) : StoredResult op e le t := by
  obtain ⟨conversion,_,h,done,back⟩ := stored le steps.scalars
  refine ⟨conversion,h,done,back,?_⟩
  rintro rfl i d hit
  obtain ⟨y,inc,cell⟩ := steps.checks.2.2.2 i d hit
  exact ⟨y,inc,back _ _ cell⟩

theorem ordered (steps : Reads op r s e le b n xs t) (derived : Bool) :
    ∃ prior later, Order e le r s b n xs derived t op prior later := by
  cases op with
  | mapping => exact ⟨_,_,.mapping (creates _ _ _) steps (written steps)⟩
  | filtering => exact ⟨_,_,.filtering steps (creates _ _ _) (written steps)⟩

-- The lists on the two sides of species construction are observable. No
-- map callback runs before allocation. No filter callback runs after it.
theorem timing {prior later : List ArrayCallback.Event} {derived : Bool}
    (proof : Order e le r s b n xs derived t op prior later) :
    prior ++ later = t.events ∧ prior.length = (if op = .mapping then 0 else n) ∧
      later.length = (if op = .filtering then 0 else n) := by
  cases proof with
  | mapping _ steps _ => exact ⟨rfl,rfl,steps.count⟩
  | filtering steps _ _ => exact ⟨List.append_nil _,steps.count,rfl⟩
end JsProof.Test262.TypedRABResult

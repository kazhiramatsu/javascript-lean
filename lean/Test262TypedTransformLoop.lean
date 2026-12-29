import Test262TypedTransformSyntax
import Test262TypedWithLoop

/-!
ECMA-262 2025 §§23.2.3.10, 23.2.3.22. Map writes after each call. Filter collects original values before choosing the output length. The two relations retain the callback receiver, index, and physical Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (fetches Image)

def args (a : Snapshot) (i : Nat) (x : Datum) : Invocation :=
  ⟨.object callbackId,.undef,[.primitive x,ArrayCallback.indexValue i,.object a.record.id]⟩

def invoke (b : Body) (h : Heap Unit) (inv : Invocation) : Option (Outcome Unit V) := do
  guard (decide (inv.callback = .object callbackId ∧ inv.thisArg = .undef))
  let .primitive x :: _ := inv.args | none
  return (.normal (← b.apply x),h)

def plan (a : Snapshot) (map : Bool) (b : Body) : Plan Unit :=
  ⟨⟨fun _ j => some (a.value j),invoke b,fun _ _ _ => none⟩,
   if map then .map else .filter,a.record.id,callbackId,none,a.record.length.getD 0,TypedSpecies.resultId⟩

def noBox : Assign.Boxing Unit := fun _ _ => none

structure Called (a : Snapshot) (map : Bool) (b : Body) (i : Nat) (x : Datum) (v : V) : Prop where
  read : fetches a i x
  actual : ∀ progress, (plan a map b).loop.callFor progress i (.primitive x) = some (args a i x)
  bound : ∀ strict h, ArrayCallback.BindsThis noBox TypedCallback.globalId h strict
    (args a i x).thisArg (TypedCallback.Val.implicitThis.run strict) h
  invoked : ∀ h, (plan a map b).hooks.invoke h (args a i x) = some (.normal v,h)

inductive Mapped (a : Snapshot) (b : Body) (dst : Witness) :
    Nat → Column → Column → History → History → Prop where
  | done : Mapped a b dst i [] [] h h
  | next : Called a true b i x (.primitive y) →
      Writes dst a.little i [y] [y] h t →
      Mapped a b dst (i+1) xs ys t out →
      Mapped a b dst i (x::xs) (y::ys) h out

inductive Filtered (a : Snapshot) (b : Body) : Nat → Column → Column → Prop where
  | done : Filtered a b i [] []
  | keep : Called a false b i x v → ArrayCallback.truth v = true →
      Filtered a b (i+1) xs ys → Filtered a b i (x::xs) (x::ys)
  | skip : Called a false b i x v → ArrayCallback.truth v = false →
      Filtered a b (i+1) xs ys → Filtered a b i (x::xs) ys

variable {a : Snapshot} {b : Body} {i : Nat} {x : Datum} {v : V}
    {xs ys : Column} {dst : Witness} {start last : History}

theorem called (map : Bool) (read : fetches a i x) (computed : b.apply x = some v) :
    Called a map b i x v := by
  refine ⟨read,fun _ => ?_,?_,?_⟩
  · cases map <;> rfl
  · intro strict h
    cases strict
    · exact .undef
    · exact .exactValue
  · intro h
    change ((b.apply x).bind fun y => some (Objects.Completion.normal y,h)) = _
    rw [computed]
    rfl

def Reads (a : Snapshot) (i : Nat) (xs : Column) :=
  ∀ j d, atIndex xs j = some d → fetches a (i+j) d

theorem reads (image : Image a xs) : Reads a 0 xs := by
  intro j d hit
  rw [Nat.zero_add]
  exact image.cells j d hit

theorem Reads.tail (read : Reads a i (x::xs)) : Reads a (i+1) xs := by
  intro j d hit
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact read (j+1) d hit

theorem maps (read : Reads a i xs) (result : mapped b xs = some ys)
    (write : Writes dst a.little i ys ys start last) :
    Mapped a b dst i xs ys start last := by
  induction xs generalizing ys start i with
  | nil =>
    cases result
    cases write
    exact .done
  | cons x xs ih =>
    obtain ⟨y,computed,rest⟩ := unpack result
    cases y with
    | primitive d =>
      obtain ⟨ds,more,eq⟩ := unpack rest
      cases eq
      cases write with
      | cons scalar encode decode next =>
        exact .next (called _ (read 0 x rfl) computed)
          (.cons scalar encode decode .nil) (ih read.tail more next)
    | _ => cases rest

theorem filters (read : Reads a i xs) (result : filtered b xs = some ys) :
    Filtered a b i xs ys := by
  induction xs generalizing ys i with
  | nil => cases result;exact .done
  | cons x xs ih =>
    obtain ⟨v,computed,rest⟩ := unpack result
    obtain ⟨tail,more,eq⟩ := unpack rest
    have call := called false (read 0 x rfl) computed
    have step := ih read.tail more
    cases truth : ArrayCallback.truth v
    · rw [truth] at eq
      cases eq
      exact .skip call truth step
    · rw [truth] at eq
      cases eq
      exact .keep call truth step
end JsProof.Test262.TypedTransform

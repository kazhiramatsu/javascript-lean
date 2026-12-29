import Test262TypedGetterOffsets
import Test262TypedGetterBrand

/-!
Every helper callback is proved for the mutable host roster.
"arraybuffer" filters to fixed and resizable buffers. On a host with
transferToImmutable the pinned helper also selects immutable factories,
so this theorem requires the same environment check as TypedWindow.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

open TypedArrayFamily (address projection holder_node own_key)
open TypedArrayStates (inherited_getter)
open TypedArrayBrands (Observation)
open TypedArrays (live_iff live_length)

def Trial.selection : Trial → Selection
  | .buffer _ | .offset .. => .buffers
  | _ => .mutable

def Trial.check : Trial → Bool
  | .buffer n | .tag n | .inherits n => decide (n ≤ 128)
  | .size _ first n expected => decide (first = 0 ∧ n ≤ 128 ∧ expected = n)
  | .offset first off n m copied =>
    decide (first = 0 ∧ off ≤ n ∧ n ≤ 128 ∧ off ≤ m ∧ m ≤ 128 ∧ copied = 0)

def verify : Program → Bool
  | .plain g => decide (g ≠ .tag)
  | .visits _ t => t.check

def sizeKey (bytes : Bool) : Getter := if bytes then .byteLength else .length
def amount (e : Element) (bytes : Bool) (n : Nat) := number (if bytes then n*e.bytes else n)

def Runs (e : Element) (f : Factory) : Trial → Prop
  | .tag n => Name e ∧ TypedArrayProperties.propertyKey Getter.tag.key = .symbol 1 ∧
      Via n e f .tag (string e.name)
  | .buffer n => BufferView n 0 e f ∧
      Returned (span e f n 0) (.live (n*e.bytes)) .buffer (.object bufferId)
  | .inherits n =>
      Built (.via n) e f ∧ Inherits ((Request.via n).layout e f) (n*e.bytes)
  | .size bytes first n expected =>
      (bytes = true → Width e ∧ Exact (expected*e.bytes)) ∧
      Direct 0 e (sizeKey bytes) (number first) ∧ Via n e f (sizeKey bytes) (amount e bytes expected)
  | .offset first off n m last =>
      Width e ∧ Exact (off*e.bytes) ∧ Direct 0 e .byteOffset (number first) ∧
      BufferView n off e f ∧
      Returned (span e f n off) (.live (n*e.bytes)) .byteOffset (number (off*e.bytes)) ∧
      Copied m off last e f

theorem ran {flags : Features} {f : Factory} {t : Trial}
    (e : Element) (ok : t.check = true) (member : f ∈ factories t.selection flags) : Runs e f t := by
  cases t with
  | tag n => exact ⟨named _,rfl,via (n:=n) (show n ≤ 128 from of_decide_eq_true ok) e member .tag⟩
  | buffer n =>
    have got := bufferView (n:=n) (show n ≤ 128 from of_decide_eq_true ok) (Nat.zero_le n) e member
    exact ⟨got,got.read .buffer⟩
  | inherits n =>
    exact ⟨(via (n:=n) (show n ≤ 128 from of_decide_eq_true ok) e member .buffer).1,inherited _ _⟩
  | size b first n expected =>
    obtain ⟨rfl,smallN,eq⟩ := of_decide_eq_true ok
    subst expected
    have firstRead := direct (n:=0) (Nat.zero_le _) e (sizeKey b)
    have secondRead := via (n:=n) smallN e member (sizeKey b)
    refine ⟨fun _ => ⟨width _,exact_width smallN e⟩,?_,?_⟩
    · cases b with
      | false => exact firstRead
      | true =>
        change Direct 0 e .byteLength (number (0*e.bytes)) at firstRead
        rw [Nat.zero_mul] at firstRead
        exact firstRead
    · cases b <;> exact secondRead
  | offset first off n m copiedVal =>
    obtain ⟨rfl,fitsN,smallN,fitsM,smallM,rfl⟩ := of_decide_eq_true ok
    have got := bufferView smallN fitsN e member
    exact ⟨width _,exact_width (Nat.le_trans fitsN smallN) e,
      direct (n:=0) (Nat.zero_le _) e .byteOffset,got,got.read .byteOffset,
      copied smallM fitsM e member⟩

def factoryFilter (f : Factory) :=
  decide (f = .buffer ∨ f = .immutable) || tracks f

def helper (flags : Features) : Selection → List Factory
  | .mutable => flags.factories
  | .buffers => flags.factories.filter factoryFilter

theorem helper_eq {flags : Features} (host : TypedWindow.Environment flags) (sel : Selection) :
    helper flags sel = factories sel flags := by
  obtain ⟨i,r,b⟩ := flags
  obtain ⟨h⟩ := host
  change b = false at h
  subst b
  cases i <;> cases r <;> cases sel <;> rfl

def Passed : Program → Prop
  | .plain g => Four g
  | .visits k t => ∀ flags : Features, TypedWindow.Environment flags → ∀ half,
      TypedRange.Sequence (fun f => Visits (fun e => Runs e f t) (k.elements half))
        (helper flags t.selection)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | plain g => exact four (of_decide_eq_true ok)
  | visits k t =>
    intro flags env half
    rw [helper_eq env]
    exact TypedRange.sequence fun _ member =>
      TypedArrayFamily.visits_iff.mpr fun e _ => ran e ok member

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedGetter

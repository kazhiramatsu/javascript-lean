import Test262ArrayBoundaryRead
import Test262ArrayCoercionRealm

/-!
The intrinsic Array prototype starts with writable length zero.
An absent ordinary property is required through its entire chain
before the Array exotic indexed definition. Fresh ordinary receiver
lookup of Object.prototype.toString precedes the tag operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBoundary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayLocked (Made)
open Arrays.Locked (Ready)
open Integrity (close)
open Arrays (maxLength)

set_option exponentiation.threshold 4096
open ArrayCoercion (arrayProto array initial Memory inert intrinsicText src)
open Iteration.Indexed (read get_data)

def tagger : Tagging.Operations ArrayCoercion.Book where
  realm := ⟨ArrayCoercion.objectProto,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ i => decide (i = arrayProto),fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get := fun h i k r => Objects.get inert h i k r h.nodes.length

def Mutation.apply (p : Mutation) : Option Object := do
  let k := indexKey p.index
  guard (decide (p.index < maxLength))
  guard (decide (search initial arrayProto k initial.nodes.length = some none))
  let (true,o) := Arrays.writeElement array 0 true k (.primitive p.value) | none
  return o

def resulting (o : Object) := initial.setNode arrayProto o

def Mutation.verify (p : Mutation) : Bool :=
  (p.apply.bind fun o => do
    let h := resulting o
    guard (p.checks.all (fun q => decide (read h arrayProto q.1 = some (.primitive q.2))))
    guard (decide (read h src toStringKey = some (.object intrinsicText)))
    let (.normal tag,_) ← Tagging.run tagger h (.object arrayProto) | none
    guard (decide (tag = .primitive (.text p.tag)))
    return ()).isSome

def Mutation.Effect (p : Mutation) (o : Object) : Prop :=
  Search initial arrayProto (indexKey p.index) initial.nodes.length none ∧
  Arrays.writeElement array 0 true (indexKey p.index) (.primitive p.value) = (true,o) ∧
  Arrays.lengthOf o = some (p.index + 1,true) ∧
  ∀ q, q ≠ indexKey p.index → q ≠ lengthKey → o.own q = array.own q

theorem Mutation.applied {p : Mutation} {o} (ok : p.apply = some o) : p.Effect o := by
  obtain ⟨_,bound,ok⟩ := unpack ok
  obtain ⟨_,none,ok⟩ := unpack ok
  have idx := Arrays.indexKey_parses (i := p.index) (of_decide_eq_true (guarded bound))
  cases got : Arrays.writeElement array 0 true (indexKey p.index) (.primitive p.value) with
  | mk accept after =>
    rw [got] at ok
    cases accept <;> cases ok
    have growth := Arrays.write_length (Arrays.index_ne_length idx) (by rfl) got
    rw [Arrays.eligible_iff.mpr ⟨_,idx,Nat.zero_le _⟩,idx] at growth
    exact ⟨search_iff.mpr (of_decide_eq_true (guarded none)),got,growth,
      fun _ diff notLength => Arrays.write_frame diff notLength got⟩

def Reads (h : Memory) (i : Nat) (k : Key) (v : V) :=
  Get inert h i k (.object i) h.nodes.length (.normal v,h)

def Mutation.Passed (p : Mutation) : Prop := ∃ o, p.Effect o ∧
  (∀ q ∈ p.checks, Reads (resulting o) arrayProto q.1 (.primitive q.2)) ∧
  Reads (resulting o) src toStringKey (.object intrinsicText) ∧
  ∃ t, Tagging.Describes tagger (resulting o) (.object arrayProto) (.normal (.primitive (.text p.tag)),t)

private theorem hit {x : Option Unit} (ok : x.isSome = true) : x = some () := by
  cases x with
  | none => cases ok
  | some u => cases u;rfl

theorem Mutation.sound {p : Mutation} (ok : p.verify = true) : p.Passed := by
  rw [verify] at ok
  have checked := hit ok
  obtain ⟨o,built,checks⟩ := unpack checked
  obtain ⟨_,each,checks⟩ := unpack checks
  obtain ⟨_,lookup,checks⟩ := unpack checks
  have fields := guarded each
  rw [Values.checked_all] at fields
  refine ⟨o,applied built,fun q h => get_data (of_decide_eq_true (fields q h)) _,
    get_data (of_decide_eq_true (guarded lookup)) _,?_⟩
  obtain ⟨⟨status,t⟩,tag,rest⟩ := unpack checks
  cases status with
  | normal v =>
    obtain ⟨_,right,_⟩ := unpack rest
    cases of_decide_eq_true (guarded right)
    exact ⟨t,Tagging.sound tag⟩
  | _ => cases rest
end JsProof.Test262.ArrayBoundary

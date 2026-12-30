import ObjectIntlFormatSettings
import ObjectIntlBound

/-!
Ordinary dense singleton locale lists and data-only option records.
Each lookup uses the existing heap and traversal rules. Coercing an
omitted options argument allocates a null-prototype object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Values (Text)
open Options (field)
open ArrayCallback.Dense (buffer data)
open Locales (text Present present)
open Digits.Access (Walk)

def key := field "toLocaleString"
def formatKey := field "format"
def prototype (j : Nat) := ({prototype:=some 0} : Object).put key (.data (.object j) true false true)
def formatSlot := Descriptor.accessor (some 9) none false true
def holder := ({prototype:=some 0} : Object).put formatKey formatSlot
def list (r : Request) := buffer (some 0) (r.locales.tag.toList.map text)
def initial (r : Request) : Bound.State :=
  ⟨[{},prototype 7,prototype 8,holder,{prototype:=some 0},list r,r.options.bag,
    {prototype:=some 4},{prototype:=some 4},{prototype:=some 4}],{}⟩

structure Frame (r : Request) (h : Bound.State) : Prop where
  root : h.node 0 = some {}
  number : h.node 1 = some (prototype 7)
  big : h.node 2 = some (prototype 8)
  format : h.node 3 = some holder
  array : h.node 5 = some (list r)
  bag : h.node 6 = some r.options.bag

theorem start (r : Request) : Frame r (initial r) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {r : Request} {h : Bound.State}

theorem Frame.allocated (a : Frame r h) (o : Object) : Frame r (h.allocate o).2 :=
  ⟨Heap.allocate_preserves a.root _,Heap.allocate_preserves a.number _,
   Heap.allocate_preserves a.big _,Heap.allocate_preserves a.format _,
   Heap.allocate_preserves a.array _,Heap.allocate_preserves a.bag _⟩

theorem Frame.created (a : Frame r h) :
    Frame r (Bound.create .number 3 h).2 := by
  obtain ⟨one,two,three,four,five,six⟩ := a.allocated {prototype:=some 3}
  exact ⟨one,two,three,four,five,six⟩

theorem Frame.bound (a : Frame r h) (i : Nat) :
    Frame r (Bound.remember .number 4 i h).2 := by
  obtain ⟨one,two,three,four,five,six⟩ := a.allocated {prototype:=some 4}
  exact ⟨one,two,three,four,five,six⟩

def Reads (r : Request) (h : Bound.State) :=
  ∀ s, r.locales.tag = some s → Parsed r.locales s ∧ ∀ call,
    (ArrayCallback.Dense.base call).get h 5 Assign.lengthKey =
      some (.normal (ArrayCallback.indexValue 1),h) ∧ Present call h 5 0 1 (text s)

theorem Frame.locales (a : Frame r h) : Reads r h := by
  intro s tag
  have arr := a.array
  rw [list,tag] at arr
  change h.node 5 = some (buffer (some 0) [text s]) at arr
  exact ⟨parsed tag,fun call =>
    ⟨(data call arr (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue 1)
        (w:=true) (e:=false) (c:=false) rfl).2,
      present call arr (show 1 ≤ Arrays.maxLength by decide) Nat.zero_lt_one rfl⟩⟩

def stage (r : Request) (h : Bound.State) :=
  if r.options = .omitted then (h.allocate {}).2 else h

def address (r : Request) (h : Bound.State) :=
  if r.options = .omitted then h.nodes.length else 6

def ordinary (r : Request) : Object :=
  if r.options = .omitted then {} else r.options.bag

theorem Frame.staged (a : Frame r h) : Frame r (stage r h) := by
  rw [stage];split
  · exact a.allocated _
  · exact a

theorem empty (call : Calls Bound.Data) {i : Nat} (hit : h.node i = some {})
    (names : List String) : Walk call h i {} names := by
  induction names with
  | nil => exact .done
  | cons k ks ih => exact .next ⟨none,.missing hit rfl rfl,.absent⟩ ih

theorem Frame.options (a : Frame r h) (call : Calls Bound.Data) :
    Walk call (stage r h) (address r h) (ordinary r) (Options.names .number) := by
  unfold stage address ordinary
  by_cases omitted : r.options = .omitted
  · rw [ite_eq_left omitted,ite_eq_left omitted,ite_eq_left omitted]
    exact empty call (Heap.node_allocate _ _) _
  · rw [ite_eq_right omitted,ite_eq_right omitted,ite_eq_right omitted]
    exact Digits.Access.walk call a.root a.bag (Digits.Access.plain _) _

theorem Frame.bagRead (r : Request) :
    Digits.Access.Read (ordinary r) r.options.digits := by
  rw [ordinary]
  split
  · next yes => rw [yes];exact Digits.Access.interpreted rfl
  · exact (checked (fun _ => 0) _).read

end JsProof.Objects.Intl.Format

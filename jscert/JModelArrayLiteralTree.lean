import ObjectArrayLiteralFrame
import FlowLinearGuard

/-! A parent reserves a fresh identity before any of its children.
Absent cells remain holes through commitment. The builder is independent
of the caller's branding store and of any syntax for reading the result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Objects.Arrays (Factory Contents Slots)

open Flow.Linear (Code)
variable {S : Type} {f : Factory S} {h t : Heap S} {i : ObjectId}
  {xs : Slots} {es : Contents}

def reserve (f : Factory S) : Code (Heap S) ObjectId :=
  .read fun h => .write (f.reserve h) (.done h.nodes.length)

def commit (f : Factory S) (id : ObjectId) (xs : Slots) : Code (Heap S) Unit :=
  require (xs.length ≤ Arrays.maxLength) <|
    .read fun h =>
    .write (h.setNode id (Arrays.build f.prototype xs.length xs)) (.done ())

theorem reserved : Runs machine (reserve f) h i t ↔ i = h.nodes.length ∧ t = f.reserve h := by
  rw [reserve,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  exact ⟨fun ⟨eq,post⟩ => ⟨eq.symm,post.symm⟩,fun ⟨eq,post⟩ => ⟨eq.symm,post.symm⟩⟩

theorem committed : Runs machine (commit f i xs) h () t ↔
    ∃ o, Arrays.literal f.prototype xs = some o ∧ t = h.setNode i o := by
  rw [commit,require_iff,Runs.read_iff,Runs.write_iff,Runs.done_iff,Arrays.literal]
  by_cases fits : xs.length ≤ Arrays.maxLength
  · rw [ite_eq_left fits]
    exact ⟨fun ok => ⟨_,rfl,ok.2.2.symm⟩,fun ⟨_,eq,after⟩ => by cases eq; exact ⟨fits,rfl,after.symm⟩⟩
  · rw [ite_eq_right fits]
    exact ⟨fun ok => False.elim (fits ok.1),fun ⟨_,eq,_⟩ => by cases eq⟩

def prepend (x : Option Objects.Value) (rest : Code (Heap S) Slots) : Code (Heap S) Slots :=
  rest.bind fun xs => .done (x::xs)

theorem prepended {x rest} : Runs machine (prepend x rest) h xs t ↔
    ∃ more, Runs machine rest h more t ∧ xs = x::more := by
  rw [prepend,Runs.bind_iff]
  constructor
  · rintro ⟨more,_,head,last⟩
    cases last
    exact ⟨_,head,rfl⟩
  · rintro ⟨more,head,rfl⟩
    exact ⟨_,_,head,.done⟩

def nested (f : Factory S) (child : Code (Heap S) Slots) : Code (Heap S) ObjectId :=
  (reserve f).bind fun i =>
    child.bind fun slots => (commit f i slots).bind fun _ => .done i

theorem nested_iff {child} : Runs machine (nested f child) h i t ↔
    i = h.nodes.length ∧ ∃ xs u obj, Runs machine child (f.reserve h) xs u ∧
      Arrays.literal f.prototype xs = some obj ∧ t = u.setNode i obj := by
  rw [nested,Runs.bind_iff]
  constructor
  · rintro ⟨j,s,before,more⟩
    obtain ⟨rfl,rfl⟩ := reserved.mp before
    obtain ⟨xs,u,ran,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,post,last⟩ := Runs.bind_iff.mp rest
    cases last
    obtain ⟨o,made,eq⟩ := committed.mp post
    exact ⟨rfl,xs,u,o,ran,made,eq⟩
  · rintro ⟨rfl,xs,u,o,ran,made,rfl⟩
    exact ⟨_,_,reserved.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,ran,Runs.bind_iff.mpr ⟨(),_,committed.mpr ⟨o,made,rfl⟩,.done⟩⟩⟩

def cells (f : Factory S) : Contents → Code (Heap S) Slots
  | .empty => .done []
  | .hole tail => prepend none (cells f tail)
  | .item x tail => prepend (some x) (cells f tail)
  | .nested child tail => (nested f (cells f child)).bind fun i =>
      prepend (some (.object i)) (cells f tail)

def create (f : Factory S) (es : Contents) := nested f (cells f es)

end JsProof.JSCert.Registered.ArrayLiteralVM

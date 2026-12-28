import Test262TypedCtorProtoRealm
import ObjectLineage
import ObjectArrayCreate
import Test262TypedArrayIndexSearch

/-!
Project the concrete invocation to geometry. A typed-array copy
starts with a live view. A buffer operand requires a valid length
at the new ArrayBuffer expression. Empty [] and {} take distinct
initialization paths. The "constructor" read goes through the actual
integer-indexed key dispatch before ordinary inherited lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Visits)
open KeyedTable.Read (take word text Reader Atom)
open Assignments (ascii)
open TypedCallback.Read (binding raises simple same finish)
open ConstructorRealm (protoKey Realm)
open TypedArrays.Construction (Argument Geometry Constructs)

open TypedArrays.Construction (layout Initialized run run_iff)
open TypedArrayIndex (Snapshot fetch)
open SpeciesConstructor (ctorKey)
open TypedArrayBrands (array_valid)

def source (e : Element) (n : Nat) :=
  (Geometry.mk (some bufferId) n).witness e sourceId

def Input.arg (e : Element) : Input → Argument
  | .absent => .absent
  | .count n => .count n
  | .buffer _ n => .buffer bufferId n
  | .emptyObject => .arrayLike 0
  | .emptyList => .iterable 0
  | .concrete src n => .copy (source src n)
  | .same => .copy (source e 0)

def Input.small : Input → Bool
  | .count n | .buffer _ n | .concrete _ n => decide (n ≤ 64)
  | _ => true

def EmptyRecord : World := ⟨[proto none objectCtor,{prototype := some 0}],()⟩

def NewSource (e : Element) (n : Nat) :=
  let store : TypedArrayBrands.Store := {}
  let after := store.withArray e n
  let index := (store.withBuffer e n).next
  TypedArrays.validate after.slots after.load (.object index) =
    .normal ⟨index,store.view e n,.live (n*e.bytes)⟩ ∧
  (source e n).length = some n

theorem source_ready (e : Element) (n : Nat) : NewSource e n :=
  ⟨array_valid _ _ _,Geometry.live _ _ _⟩

-- The two constructors have distinct brands and share the fixed
-- byte length. There are no other agents, grow, resize or detach calls.
def Input.shared : Input → Bool
  | .buffer shared _ => shared
  | _ => false

theorem fixed_backing (e : Element) (n : Nat) :
    (Input.buffer true n).shared = true ∧ (Input.buffer false n).shared = false ∧
    (Input.buffer true n).arg e = (Input.buffer false n).arg e :=
  ⟨rfl,rfl,rfl⟩

def Input.Prepared (e : Element) (x : Input) : Prop :=
  x.small = true ∧ (x.arg e).Prepared ∧
  match x with
  | .buffer _ n => DataViews.toIndex (Number.ofNat n) = .ok n
  | .concrete src n => DataViews.toIndex (Number.ofNat n) = .ok n ∧ NewSource src n
  | .same => NewSource e 0
  | .emptyObject =>
    Get calls EmptyRecord 1 (.symbol 0) (.object 1) 2 (.normal .undef,EmptyRecord) ∧
    Get calls EmptyRecord 1 (key "length") (.object 1) 2 (.normal .undef,EmptyRecord)
  | .emptyList => Arrays.literal (some 0) [] = some (Arrays.build (some 0) 0 [])
  | _ => True

theorem Input.prepared {x : Input} (e : Element) (small : x.small = true) :
    x.Prepared e := by
  refine ⟨small,?_,?_⟩
  · cases x with
    | count n => exact DataViews.index_natural (Nat.le_trans (of_decide_eq_true small) (by decide))
    | _ => trivial
  · cases x with
    | buffer => exact DataViews.index_natural (Nat.le_trans (of_decide_eq_true small) (by decide))
    | concrete => exact ⟨DataViews.index_natural (Nat.le_trans (of_decide_eq_true small)
        (by decide)),source_ready _ _⟩
    | same => exact source_ready _ _
    | emptyObject => exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩
    | emptyList => rfl
    | _ => trivial

def Proto.ctor : Proto → ObjectId
  | .custom => objectCtor
  | .current => localCtor
  | .remote => foreignCtor

def ReadBack (w : Witness) (h : World) (p : Proto) : Prop :=
  (∀ r, Lineage.objectGet r h (.object w.id) = some (.normal (.object p.id),h)) ∧
  ∀ little bytes, fetch calls ⟨w,little,bytes⟩ h ctorKey (.object w.id) 3 =
    some (.normal (.object p.ctor),h)

theorem readBack (e : Element) (t : Target) (p : Proto) (g : Geometry) :
    ReadBack (g.witness e t.world.nodes.length) (g.put e p.id t.world).2 p := by
  constructor
  · intro r
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨_,g.present e p.id t.world,rfl⟩
  · intro le bytes
    have ordinary : TypedArrayIndex.Classified ctorKey .ordinary :=
      TypedArrayIndex.classified_iff.mp rfl
    rw [TypedArrayIndex.ordinary_fetch ordinary]
    obtain ⟨attach,n⟩ := g
    cases p <;> cases attach <;> rfl

theorem fresh_copy {t : Target} {e : Element} {w : Witness} {g : Geometry}
    (init : Initialized e (.copy w) g) :
    (g.witness e t.world.nodes.length).view.buffer ≠ bufferId ∧
    (g.witness e t.world.nodes.length).id ≠ sourceId ∧
    (g.witness e t.world.nodes.length).view.offset = 0 := by
  cases init
  exact ⟨(fun h => by cases h),(fun h => by cases h),rfl⟩

theorem shared_buffer {e : Element} {n : Nat} {g : Geometry} (i : ObjectId)
    (init : Initialized e (.buffer bufferId n) g) :
    (g.witness e i).view.buffer = bufferId ∧
    (g.witness e i).capacity = .live n := by
  cases init with
  | attached _ exactBytes => exact ⟨rfl,congrArg TypedArrays.Capacity.live exactBytes⟩

def CtorClaim (p : Proto) : Option Bool → Prop
  | none => True
  | some object => p.ctor = if object then objectCtor else localCtor

def checkCtor (p : Proto) : Option Bool → Bool
  | none => true
  | some object => decide (p.ctor = if object then objectCtor else localCtor)

theorem ctor_iff {p : Proto} {q : Option Bool} : checkCtor p q = true ↔ CtorClaim p q := by
  cases q with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some => rw [checkCtor,CtorClaim,decide_eq_true_eq]

inductive Observed (t : Target) (e : Element) (a : Argument) : Expected → Prop where
  | thrown : t = .accessor →
    Constructs t.ops e intrinsic targetId a t.world (.throwValue (.object (error t.world).1),(error t.world).2) →
    Get calls (error t.world).2 (error t.world).1 ctorKey (.object (error t.world).1) 2
      (.normal (.object exceptionCtor),(error t.world).2) →
    Observed t e a .thrown
  | made : t.chosen = some p → Initialized e a g →
    Constructs t.ops e intrinsic targetId a t.world (g.put e p.id t.world) →
    ReadBack (g.witness e t.world.nodes.length) (g.put e p.id t.world).2 p →
    CtorClaim p q → Observed t e a (.normal p q)

def observe (t : Target) (e : Element) (a : Argument) : Expected → Bool
  | .thrown => decide (t = .accessor)
  | .normal p q => decide (t.chosen = some p) && (layout e a).isSome && checkCtor p q

theorem observed_iff {t : Target} {e : Element} {a : Argument} {x : Expected}
    (pre : a.Prepared) : observe t e a x = true ↔ Observed t e a x := by
  constructor
  · intro ok
    cases x with
    | thrown =>
      have eq : t = .accessor := of_decide_eq_true ok
      subst t
      exact .thrown rfl ⟨pre,.thrown (.thrown failure.1)⟩ failure.2.2
    | normal p q =>
      rw [observe,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,ctor_iff] at ok
      obtain ⟨⟨chosen,hit⟩,ctor⟩ := ok
      cases output : layout e a with
      | none => rw [output] at hit;cases hit
      | some g =>
        have init := TypedArrays.Construction.initialized_iff.mp output
        exact .made chosen init ⟨pre,.normal (Target.selected chosen)
          ⟨g,init,Heap.allocate_fresh _ {},rfl,g.present _ _ _,g.live _ _⟩⟩
          (readBack _ _ _ _) ctor
  · intro yes
    cases yes with
    | thrown eq _ _ => exact decide_eq_true eq
    | made chosen init _ _ claim =>
      rw [observe,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        TypedArrays.Construction.initialized_iff.mpr init,ctor_iff]
      exact ⟨⟨chosen,rfl⟩,claim⟩
end JsProof.Test262.TypedCtorProto

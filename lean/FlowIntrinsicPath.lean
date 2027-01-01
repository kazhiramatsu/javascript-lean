import FlowIntrinsicRead
import Test262IntrinsicTypeRules

/-!
Resolve a global, a direct field or a prototype member. Intermediate
identities come from the reads, including prototype access. A non-object
base cannot be used as a holder in this ordinary-intrinsic fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicTypeComposition
open Objects IntrinsicType IntrinsicPlans
open IntrinsicOwn (HasSlot Reads)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {gl i j : ObjectId}
  {path : IntrinsicType.Path} {claim : IntrinsicType.Claim} {calls : Callability}
  {v x : V} {p : IntrinsicType.Program} {probe : Probe} {shape : IntrinsicType.Shape}

def object (i : ObjectId) (k : Key) : Code S ObjectId :=
  (read i k).bind fun
    | .object j => .done j
    | _ => .blocked "expected an object on the intrinsic path"

theorem object_iff {k : Key} : Runs sys (object i k) h j t ↔
    Reads h i k (.object j) ∧ h = t := by
  rw [object,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,got,last⟩
    obtain ⟨seen,rfl⟩ := read_iff.mp got
    cases v <;> cases last
    exact ⟨seen,rfl⟩
  · rintro ⟨seen,rfl⟩
    exact ⟨.object j,_,read_iff.mpr ⟨seen,rfl⟩,.done⟩

theorem follow_iff {A : Type} {a : A} {k : Key} {next : ObjectId → Code S A} :
    Runs sys ((object i k).bind next) h a t ↔
      ∃ j, Reads h i k (.object j) ∧ Runs sys (next j) h a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨seen,rfl⟩ := object_iff.mp first
    exact ⟨_,seen,last⟩
  · rintro ⟨_,seen,last⟩
    exact ⟨_,_,object_iff.mpr ⟨seen,rfl⟩,last⟩

def resolve (gl : ObjectId) : IntrinsicType.Path → Code S V
  | .global name => read gl (key name)
  | .field name k => (object gl (key name)).bind fun i => read i (key k)
  | .member name k =>
    (object gl (key name)).bind fun i =>
      (object i (key "prototype")).bind fun j => read j (key k)

theorem resolve_iff : Runs sys (resolve gl path) h v t ↔ Resolves h gl path v ∧ h = t := by
  constructor
  · intro run
    cases path with
    | global =>
      obtain ⟨seen,eq⟩ := read_iff.mp run
      exact ⟨.global seen,eq⟩
    | field =>
      obtain ⟨_,start,last⟩ := follow_iff.mp run
      obtain ⟨seen,eq⟩ := read_iff.mp last
      exact ⟨.field start seen,eq⟩
    | member =>
      obtain ⟨_,start,more⟩ := follow_iff.mp run
      obtain ⟨_,proto,last⟩ := follow_iff.mp more
      obtain ⟨seen,eq⟩ := read_iff.mp last
      exact ⟨.member start proto seen,eq⟩
  · rintro ⟨resolved,rfl⟩
    cases resolved with
    | global seen => exact read_iff.mpr ⟨seen,rfl⟩
    | field start seen => exact follow_iff.mpr ⟨_,start,read_iff.mpr ⟨seen,rfl⟩⟩
    | member start proto seen =>
      exact follow_iff.mpr ⟨_,start,follow_iff.mpr ⟨_,proto,read_iff.mpr ⟨seen,rfl⟩⟩⟩

theorem resolved_unique (a : Resolves h gl path v) (b : Resolves h gl path x) : v = x :=
  (deterministic ((resolve_iff (sys := system)).mpr ⟨a,rfl⟩) (resolve_iff.mpr ⟨b,rfl⟩)).1

def measure (calls : Callability) (v : V) : Probe → Code S V
  | .typeOf => .done (typeOf calls v)
  | .arity =>
    match v with
    | .object i => read i (key "length")
    | _ => .blocked "expected function metadata"

theorem measure_iff : Runs sys (measure calls v probe) h x t ↔
    Observed h calls probe v x ∧ h = t := by
  constructor
  · intro run
    cases probe with
    | typeOf =>
      obtain ⟨eq,state⟩ := Runs.done_iff.mp run
      exact ⟨.typeOf eq,state⟩
    | arity =>
      cases v with
      | primitive | symbol => cases run
      | object =>
        obtain ⟨seen,eq⟩ := read_iff.mp run
        exact ⟨.arity seen,eq⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | typeOf eq => exact Runs.done_iff.mpr ⟨eq,rfl⟩
    | arity seen => exact read_iff.mpr ⟨seen,rfl⟩

def compare (calls : Callability) (v : V) (probe : Probe) (expected : V) : Code S Unit :=
  (measure calls v probe).bind fun actual => ensure (decide (actual = expected))

theorem compare_iff : Runs sys (compare calls v probe x) h () t ↔
    Observed h calls probe v x ∧ h = t := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,get,last⟩
    obtain ⟨seen,rfl⟩ := measure_iff.mp get
    obtain ⟨yes,eq⟩ := ensure_iff.mp last
    cases of_decide_eq_true yes
    exact ⟨seen,eq⟩
  · exact fun ⟨obs,eq⟩ =>
      ⟨_,_,measure_iff.mpr ⟨obs,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,eq⟩⟩

end JsProof.Test262.IntrinsicTypeComposition

import FlowTemporalPrecisionResult

/-!
Allocate the options object at the correct boundary. An omitted argument
and an explicit undefined have different argument lists. Neither passes
an object identifier for a default bag that has not yet been allocated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalWorld (allocate allocate_iff)
open TemporalDeltaComposition (after_copy)

def identifier (bag : Bag) (i : ObjectId) : Option ObjectId :=
  if bag.supplied then some i else none

def arguments (bag : Bag) (j : ObjectId) (current : Option ObjectId) : List V :=
  match current with
  | some i => [.object j,.object i]
  | none => match bag with
    | .missing => [.object j,.undef]
    | _ => [.object j]

theorem argv (bag : Bag) (i j : ObjectId) :
    arguments bag j (identifier bag i) = bag.arguments j i := by cases bag <;> rfl

def supply (r : TemporalInvalid.Realm) (fn : ObjectId) (bag : Bag) :
    Code S (Option ObjectId) :=
  if bag.supplied then (allocate (bag.object r fn)).bind fun id => .done (some id)
    else .done none

theorem supply_iff :
    Flow.Runs sys (supply r fn bag) w (identifier bag i) t ↔ Before r fn bag w i t := by
  rw [supply,identifier,Before]
  cases bag.supplied with
  | false =>
    change Flow.Runs sys (.done (none : Option ObjectId)) w none t ↔ t = w
    rw [Flow.Runs.done_iff,and_iff_right rfl,eq_comm]
  | true =>
    simp only [ite_true,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,alloc,done⟩
      cases done
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp alloc
      exact ⟨(World.push_state w (bag.object r fn) none).1,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩
      exact ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩

def defaults (r : TemporalInvalid.Realm) (fn : ObjectId) (bag : Bag) :
    Option ObjectId → Code S ObjectId
  | some i => if bag.supplied then .done i else .blocked "unexpected default argument"
  | none => if bag.supplied then .blocked "missing options object"
            else allocate (bag.object r fn)

theorem defaults_iff {current : Option ObjectId} :
    Flow.Runs sys (defaults r fn bag current) u i v ↔
    current = identifier bag i ∧ After r fn bag u i v := by
  rw [identifier,After]
  cases current with
  | none =>
    rw [defaults]
    cases bag.supplied with
    | true =>
      simp only [ite_true]
      exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
    | false =>
      change Flow.Runs sys (allocate (bag.object r fn)) u i v ↔
        none = (none : Option ObjectId) ∧ u.heap.node i = none ∧ i = u.heap.nodes.length ∧
        v = u.push (bag.object r fn) none
      rw [allocate_iff]
      exact ⟨fun ⟨eq,h⟩ => by cases eq; exact ⟨rfl,(World.push_state u (bag.object r fn) none).1,rfl,h.symm⟩,
        fun ⟨_,_,id,eq⟩ => ⟨id.symm,eq.symm⟩⟩
  | some supplied =>
    rw [defaults]
    cases bag.supplied with
    | true =>
      simp only [ite_true,Flow.Runs.done_iff,Option.some.injEq]
      exact and_congr_right' eq_comm
    | false =>
      exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

theorem setup (first : Before r fn bag w i t) (copied : operand r t b u)
    (last : After r fn bag u i v) : Setup r fn bag w b i t u v := by
  have tu := after_copy copied
  unfold Before at first
  unfold After at last
  cases style : bag.supplied with
  | true =>
    rw [style,ite_eq_left rfl] at first last
    obtain ⟨fresh,rfl,rfl⟩ := first
    cases last
    obtain ⟨_,node,blank,wt⟩ := World.push_state w (bag.object r fn) none
    have kept := tu.2 _ _ node
    refine ⟨?_,copied,?_,kept.1,kept.2.trans blank,wt,tu⟩
    · rw [Before,style,ite_eq_left rfl]; exact ⟨fresh,rfl,rfl⟩
    · rw [After,style,ite_eq_left rfl]
  | false =>
    rw [style,ite_eq_right (by decide)] at first last
    cases first
    obtain ⟨fresh,rfl,rfl⟩ := last
    obtain ⟨_,node,blank,uv⟩ := World.push_state u (bag.object r fn) none
    refine ⟨?_,copied,?_,node,blank,World.unchanged _,World.append tu uv⟩
    · rw [Before,style]; rfl
    · rw [After,style]; exact ⟨fresh,rfl,rfl⟩

end JsProof.Test262.TemporalPrecisionComposition

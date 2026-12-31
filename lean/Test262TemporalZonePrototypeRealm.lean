import Test262TemporalZonePrototypeInstall

/-!
The projected realm includes ten native getter functions, two arrays,
and separate constructors and prototypes for the called class and
ZonedDateTime. The historical property "calendar" is absent.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Op Live Ready)
open TemporalPartialAccess (replace Outside)
variable {S : Type} {base t u v : World S} {w : World Unit} {r : Realm} {f : Family}
  {i j a : ObjectId} {strict : Bool} {k : Key} {ks : List Key} {o : Object}
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
variable {s : Site}

def names := ["year","month","monthCode","day","hour","minute","second",
  "millisecond","microsecond","nanosecond","calendar"]
def keys := names.map key

def native : Object :=
  {prototype := some 1, properties := (names.take 10).zipIdx.map fun (n,b) =>
    (key n,.accessor (some (10+b)) none false true)}

def fields := names.map (fun n => some (GeneratorMeta.str n))
def list := Arrays.build (some 2) names.length fields
def empty := Arrays.build (some 2) 0 []

def realm (s : Site) : Realm :=
  ⟨⟨0,1,2,3,fun f => if f = .zonedDateTime then 9 else if f = s.family then 4 else 22,5,
      fun i => i == 3 || i == 5 || (7 ≤ i && i < 9) || (10 ≤ i && i < 20) || 23 ≤ i⟩,6,7⟩

def root (s : Site) : Object :=
  (box s.family.name 3).put (key "ZonedDateTime") (.data (.object 8) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[root s,{},{},ctor s,box s.op.name 5,{},box "constructor" 7,{},TemporalBuiltin.Example.owner 9,
    native] ++ List.replicate 10 ({} : Object) ++ [empty,list,{},{prototype := some 1}],()⟩,fun _ => none,0⟩

theorem fieldsOpen {ks : List Key} (ok : ks.all (fun k => oldSlot (native.own k)) = true) :
    ∀ k ∈ ks, oldSlot (native.own k) = true := by
  induction ks with
  | nil => intro _ m; cases m
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro j mem
    cases mem with
    | head => exact first
    | tail _ m => exact ih rest j m

theorem pristine :
    OpenFields keys native ∧ keys.Nodup ∧ Saved 1 native (key "calendar") = none ∧
    Arrays.literal (some 2) fields = some list ∧ Arrays.literal (some 2) [] = some empty := by
  have lookup : keys.all (fun k => oldSlot (native.own k)) = true := by decide
  exact ⟨⟨rfl,fieldsOpen lookup⟩,by decide,rfl,rfl,rfl⟩

def FamilyOK (s : Site) := s.family = .date ∨ s.family = .duration

structure Available (s : Site) (w : World Unit) : Prop where
  live : Live (realm s) s w
  zone : ValueSlot w.heap 0 "ZonedDateTime" 8
  prototype : PrototypeSlot w.heap 8 9
  actual : w.heap.node 20 = some empty
  fields : w.heap.node 21 = some list

theorem available (h : FamilyOK s) (p : Outside (world s) 9 w) : Available s w := by
  have proto : (realm s).prototype s.family = 4 := by
    change (if s.family = .zonedDateTime then 9 else if s.family = s.family then 4 else 22) = 4
    rcases h with eq | eq <;> rw [eq] <;> rfl
  have fn : (realm s).fn = 5 := rfl
  refine ⟨⟨⟨root s,p.node 0 _ rfl (by decide),?_⟩,⟨ctor s,p.node 3 _ rfl (by decide),?_⟩,
    ?_,rfl,⟨box _ _,p.node 6 _ rfl (by decide),Object.own_put _ _ _⟩⟩,
    ⟨root s,p.node _ _ rfl (by decide),Object.own_put _ _ _⟩,
    ⟨_,p.node 8 _ rfl (by decide),rfl⟩,p.node _ _ rfl (by decide),p.node _ _ rfl (by decide)⟩
  · rcases h with eq | eq <;> unfold root <;> rw [eq] <;> rfl
  · rw [proto]
    unfold ctor
    cases e : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (TemporalInvalid.Example.distinct s.op)]
      rfl
  · rw [TemporalInvalid.holder,proto,fn]
    cases e : s.op.proto with
    | true => exact ⟨box _ _,p.node 4 _ rfl (by decide),Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,p.node 3 _ rfl (by decide),?_⟩
      rw [ctor,e]
      exact Object.own_put _ _ _

end JsProof.Test262.TemporalZonePrototype

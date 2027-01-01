import FlowTemporalDeltaCall

/-!
A read valid for every callback cannot have depended on an effectful
getter. Such reads survive arbitrary heap extension. This gives the
universal Available postcondition from a finite walk on the current
heap, including the length observation and every integer-index read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open Assign (indexKey lengthKey)
open IntrinsicOwn (Reads)
open TemporalTypes (Available)
variable {key : Key} {val : V} {vs : List V} {pos n : Nat}

theorem stable_read (known : Reads w.heap i key val) (later : w.extendsHeap t) :
    Reads t.heap i key val := by
  intro call
  obtain ⟨hit,whereAt,how⟩ := known refuse
  refine ⟨hit,?_,?_⟩
  · cases whereAt with
    | own node present => exact .own (later.2 _ _ node).1 present
    | missing node absent endOf => exact .missing (later.2 _ _ node).1 absent endOf
    | parent _ _ _ impossible => cases impossible
  · generalize hit.map Found.descriptor = d at how ⊢
    cases how with
    | data => exact .data
    | absent => exact .absent
    | missing => exact .missing

def Elements (w : World S) (i pos : Nat) (vs : List V) :=
  ∀ j val, Arrays.slot (vs.map some) j = some val → Reads w.heap i (indexKey (pos+j)) val

theorem elements_cons : Elements w i pos (val::vs) ↔
    Reads w.heap i (indexKey pos) val ∧ Elements w i (pos+1) vs := by
  constructor
  · intro h
    refine ⟨h 0 val rfl,?_⟩
    intro j v hit
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact h (j+1) v hit
  · rintro ⟨one,more⟩ j v hit
    cases j with
    | zero =>
      have same : some val = some v := hit
      cases same
      exact one
    | succ j =>
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact more j v hit

def loadFrom (i pos : Nat) : Nat → Code S (List V)
  | 0 => .done []
  | n+1 => (load i (indexKey pos)).bind fun v =>
    (loadFrom i (pos+1) n).bind fun vs => .done (v::vs)

theorem load_from_iff :
    Runs sys (loadFrom i pos n) w vs t ↔ vs.length = n ∧ Elements w i pos vs ∧ w = t := by
  induction n generalizing pos vs with
  | zero =>
    rw [loadFrom,Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,fun j _ hit => (by cases j <;> cases hit),rfl⟩
    · rintro ⟨len,_,rfl⟩
      cases List.length_eq_zero_iff.mp len
      exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [loadFrom,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,tail⟩
      obtain ⟨head,rfl⟩ := load_iff.mp first
      obtain ⟨_,_,rest,endOf⟩ := Runs.bind_iff.mp tail
      cases endOf
      obtain ⟨len,more,rfl⟩ := ih.mp rest
      exact ⟨congrArg Nat.succ len,elements_cons.mpr ⟨head,more⟩,rfl⟩
    · rintro ⟨len,elts,rfl⟩
      cases vs with
      | nil => cases len
      | cons v vs =>
        obtain ⟨h,tail⟩ := elements_cons.mp elts
        exact ⟨_,_,loaded h,Runs.bind_iff.mpr
          ⟨_,_,ih.mpr ⟨Nat.succ.inj len,tail,rfl⟩,.done⟩⟩

def contents (i n : Nat) : Code S (List V) :=
  seq (slot i lengthKey (.primitive (.number (.ofNat n)))) (loadFrom i 0 n)

theorem contents_iff : Runs sys (contents i n) w vs t ↔ Available w i n 0 vs ∧ w = t := by
  rw [contents,TemporalInvalidComposition.read_step,load_from_iff]
  constructor
  · rintro ⟨length,ok,all,rfl⟩
    exact ⟨⟨(Nat.zero_add _).trans ok,fun _ later =>
      ⟨stable_read length later,fun _ _ hit => stable_read (all _ _ hit) later⟩⟩,rfl⟩
  · rintro ⟨⟨len,reads⟩,rfl⟩
    obtain ⟨length,all⟩ := reads w (World.unchanged _)
    rw [Nat.zero_add] at len
    exact ⟨length,len,all,rfl⟩

end JsProof.Test262.TemporalDeltaComposition

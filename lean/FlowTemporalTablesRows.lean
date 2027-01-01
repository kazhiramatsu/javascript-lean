import FlowTemporalTypesSamples
import Test262TemporalRoundTable

/-!
Compile nested array literals and associate the result of each row
with its source syntax. The callback plan sees the stored object
identity, never a freshly reconstructed pair of expected values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTables
open Objects Objects.Temporal TemporalWorld
open GeneratorMeta (V)
open Assign (lengthKey indexKey)
open Flow (Runs)
open TemporalTypesComposition (array array_iff array_keeps)
variable {S X : Type} {w v t z : World S} {r : TemporalInvalid.Realm}
  {sys : Machine S} {i n pos : Nat} {item : X} {val : V}
  {xs ys : List X} {entries : List (X × V)}
  {make : TemporalRound.Write S X} {view : TemporalRound.ShowRow S X}
  {step : TemporalInfinity.Step S X} {values : X → V}
  {build : X → Code S V} {check : X → V → Code S Unit} {body : X → Code S Unit}

def Makes (build : X → Code S V) (make : TemporalRound.Write S X) : Prop :=
  ∀ {sys : Machine S} {item : X} {w t : World S} {val : V},
    Runs sys (build item) w val t ↔ make item w val t

def rows (build : X → Code S V) : List X → Code S (List (X × V))
  | [] => .done []
  | x::xs => (build x).bind fun y =>
    (rows build xs).bind fun rest => .done ((x,y)::rest)

theorem rows_iff (ok : Makes build make) :
    Runs sys (rows build xs) w entries t ↔ TemporalRound.Rows make w xs entries t := by
  induction xs generalizing w entries with
  | nil =>
    rw [rows,Runs.done_iff]
    exact ⟨fun ⟨rfl,rfl⟩ => .nil,fun init => by cases init; exact ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [rows,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,head,cont⟩
      obtain ⟨_,_,tail,endOf⟩ := Runs.bind_iff.mp cont
      cases endOf
      exact .cons (ok.mp head) (ih.mp tail)
    · intro h
      cases h with
      | cons head tail =>
        exact ⟨_,_,ok.mpr head,Runs.bind_iff.mpr ⟨_,_,ih.mpr tail,.done⟩⟩

theorem rows_append :
    Trace (rows build (xs ++ ys)) w entries t ↔
      ∃ u left right, Trace (rows build xs) w left u ∧
        Trace (rows build ys) u right t ∧ entries = left ++ right := by
  induction xs generalizing w entries with
  | nil =>
    rw [List.nil_append,rows]
    constructor
    · intro run; exact ⟨_,[],_,trace_iff.mpr .done,run,rfl⟩
    · rintro ⟨_,_,_,first,rest,eq⟩
      cases trace_iff.mp first
      cases eq
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,rows,bind_iff]
    constructor
    · rintro ⟨y,_,head,tail⟩
      obtain ⟨_,_,run,out⟩ := bind_iff.mp tail
      cases trace_iff.mp out
      obtain ⟨u,left,right,one,two,eq⟩ := ih.mp run
      cases eq
      refine ⟨u,(x,y)::left,right,?_,two,rfl⟩
      rw [rows,bind_iff]
      exact ⟨_,_,head,bind_iff.mpr ⟨_,_,one,trace_iff.mpr .done⟩⟩
    · rintro ⟨u,left,right,first,last,rfl⟩
      rw [rows,bind_iff] at first
      obtain ⟨_,_,head,rest⟩ := first
      obtain ⟨tail,_,one,out⟩ := bind_iff.mp rest
      cases trace_iff.mp out
      exact ⟨_,_,head,bind_iff.mpr
        ⟨_,_,ih.mpr ⟨_,tail,right,one,last,rfl⟩,trace_iff.mpr .done⟩⟩

end JsProof.Test262.TemporalTables

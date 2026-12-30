import Test262TemporalMonthCapFields

/-!
Build the table in order from strings, tuples or records, then
preserve each entry through the allocation of every later entry.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {h h' : Heap S} {vs : List Objects.Value} {v : Objects.Value} {rs : List Entry}

def Built (r : Realm) (k : Kind) (a : Entry) (w : World S) (v : Objects.Value) (t : World S) :=
  match form k with
  | .simple => v = codeValue a ∧ t = w
  | .pair _ => ∃ j, v = Objects.Value.object j ∧ Allocated r w (tuple a) j t
  | .record => v = Objects.Value.object w.heap.nodes.length ∧ LiteralObject r w (rowFields k a) t

theorem build (r : Realm) (w : World S) (ok : Derived s xs k a) :
    ∃ v t, Built r k a w v t ∧ Visible r t.heap k a v ∧ w.extendsHeap t := by
  unfold Built Visible
  cases form k with
  | simple => exact ⟨_,w,⟨rfl,rfl⟩,rfl,World.unchanged w⟩
  | pair =>
    have bound : (tuple a).length ≤ Arrays.maxLength := by
      unfold tuple
      cases a.reference
      · exact (by decide : 1 ≤ Arrays.maxLength)
      · exact (by decide : 2 ≤ Arrays.maxLength)
    obtain ⟨t,j,made⟩ := allocate r w bound
    exact ⟨_,t,⟨j,rfl,made⟩,⟨j,rfl,made.dense⟩,made.kept⟩
  | record =>
    obtain ⟨t,obj,ex⟩ := literal r w ok.binding
    exact ⟨_,t,⟨rfl,obj⟩,⟨_,rfl,obj.2.2.1⟩,ex⟩

inductive BuiltList (r : Realm) (k : Kind) :
    World S → List Entry → List Objects.Value → World S → Prop where
  | done {w : World S} : BuiltList r k w [] [] w
  | more {w u t : World S} {a : Entry} {v : Objects.Value} {rs vs} :
    Built r k a w v u → BuiltList r k u rs vs t → BuiltList r k w (a::rs) (v::vs) t

inductive Here (r : Realm) (h : Heap S) (k : Kind) : List Entry → List Objects.Value → Prop where
  | empty : Here r h k [] []
  | more {a : Entry} {v : Objects.Value} {rs vs} :
    Visible r h k a v → Here r h k rs vs → Here r h k (a::rs) (v::vs)

theorem Here.keep (h0 : Here r h k rs vs) (keep : Preserves h h') : Here r h' k rs vs := by
  induction h0 with
  | empty => exact .empty
  | more x _ ih => exact .more (x.keep keep) ih

theorem Here.length (h0 : Here r h k rs vs) : vs.length = rs.length := by
  induction h0 with
  | empty => rfl
  | more x _ ih => rw [List.length_cons,List.length_cons,ih]

theorem buildList (r : Realm) (w : World S) (full : Complete s xs)
    (ok : rs.all (checkRow s xs k)) :
    ∃ vs t, BuiltList r k w rs vs t ∧ Here r t.heap k rs vs ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨[],w,.done,.empty,World.unchanged w⟩
  | cons a tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,u,step,here,ex⟩ := build r w (derived full ok.1)
    obtain ⟨vs,t,rest,table,e⟩ := ih u ok.2
    exact ⟨v::vs,t,.more step rest,.more (here.keep (fun _ _ node => (e.2 _ _ node).1)) table,
      World.append ex e⟩

end JsProof.Test262.TemporalMonthCap

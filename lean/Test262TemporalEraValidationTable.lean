import Test262TemporalEraValidationEntries

/-!
Track the one-to-one correspondence between parsed rows and
array values while preserving record identities through the rest of
the construction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}
variable {rs : List Row} {h h' : Heap S} {vs : List Objects.Value} {value : Objects.Value}

inductive BuiltList (r : Realm) (g : Scenario) :
    World S → List Row → List Objects.Value → World S → Prop where
  | done {w : World S} : BuiltList r g w [] [] w
  | more {w u t : World S} {a : Row} {v : Objects.Value} {rs vs} :
    Built r g a w v u → BuiltList r g u rs vs t → BuiltList r g w (a::rs) (v::vs) t

inductive Here (r : Realm) (h : Heap S) (g : Scenario) : List Row → List Objects.Value → Prop where
  | empty : Here r h g [] []
  | more {a : Row} {v : Objects.Value} {rs vs} :
    Visible r h g a v → Here r h g rs vs → Here r h g (a::rs) (v::vs)

theorem Here.keep (h0 : Here r h g rs vs) (keep : Preserves h h') : Here r h' g rs vs := by
  induction h0 with
  | empty => exact .empty
  | more x _ ih => exact .more (x.keep keep) ih

theorem Here.length (h0 : Here r h g rs vs) : vs.length = rs.length := by
  induction h0 with
  | empty => rfl
  | more x _ ih => rw [List.length_cons,List.length_cons,ih]

theorem buildList (r : Realm) (w : World S)
    (ok : rs.all (checkRow g true)) :
    ∃ vs t, BuiltList r g w rs vs t ∧ Here r t.heap g rs vs ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨[],w,.done,.empty,World.unchanged w⟩
  | cons a tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,u,step,here,ex⟩ := entry r w ok.1
    obtain ⟨vs,t,rest,table,e⟩ := ih u ok.2
    exact ⟨v::vs,t,.more step rest,.more (here.keep (fun _ _ node => (e.2 _ _ node).1)) table,
      World.append ex e⟩

end JsProof.Test262.TemporalEraValidation

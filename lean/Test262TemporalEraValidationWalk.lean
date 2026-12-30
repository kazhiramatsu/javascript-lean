import Test262TemporalEraValidationArrays

/-!
Read each calendar array entry before running its session. Every heap extension
preserves the unvisited suffix and the fields backing the remaining entries.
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

inductive Visits (strict : Bool) (r : Realm) (e : TypeErrorInfo) (g : Scenario) (yes : Bool)
    (j : ObjectId) : World S → Nat → List Row → List Objects.Value → World S → Prop where
  | done {w : World S} {n} : Dense w.heap j n [] → Visits strict r e g yes j w n [] [] w
  | next {w u t : World S} {n} {a : Row} {v : Objects.Value} {rs vs} :
    TagOrder.Read w.heap j n v → Loaded w.heap g a v → Session strict r e g a yes w u →
    Visits strict r e g yes j u (n+1) rs vs t →
    Visits strict r e g yes j w n (a::rs) (v::vs) t

theorem visit (strict : Bool) (live : Live r e g w)
    (here : Here r w.heap g rs vs) (stream : Dense w.heap j n vs)
    (ok : rs.all (checkRow g yes)) :
    ∃ t, Visits strict r e g yes j w n rs vs t ∧ w.extendsHeap t := by
  induction rs generalizing w n vs with
  | nil =>
    cases here
    exact ⟨w,.done stream,World.unchanged w⟩
  | cons a rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases here with
    | more head rest =>
      obtain ⟨one,tail⟩ := Dense.next stream
      obtain ⟨u,done,ex⟩ := session strict live ok.1
      have keep : Preserves w.heap u.heap := fun _ _ node => (ex.2 _ _ node).1
      obtain ⟨t,sub,kept⟩ := ih (live.keep ex) (rest.keep keep) (tail.keep keep) ok.2
      exact ⟨t,.next one (loaded head) done sub,World.append ex kept⟩

end JsProof.Test262.TemporalEraValidation

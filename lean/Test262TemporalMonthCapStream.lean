import Test262TemporalMonthCapTable

/-!
Read the outer array through its current heap, then destructure
and execute one complete body before the next read. Termination checks
the iterator index against the final array length.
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

inductive Visits (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period)
    (k : Kind) (j : ObjectId) : World S → Nat → List Entry → List Objects.Value → World S → Prop where
  | done {w : World S} {n} : Dense w.heap j n [] → Visits strict r s xs k j w n [] [] w
  | next {w u t : World S} {n} {a : Entry} {v : Objects.Value} {rs vs} :
    TagOrder.Read w.heap j n v → Loaded w.heap k a v → Body strict r s xs k a w u →
    Visits strict r s xs k j u (n+1) rs vs t →
    Visits strict r s xs k j w n (a::rs) (v::vs) t

theorem visit (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (here : Here r w.heap k rs vs) (stream : Dense w.heap j n vs)
    (ok : rs.all (checkRow s xs k)) :
    ∃ t, Visits strict r s xs k j w n rs vs t ∧ w.extendsHeap t := by
  induction rs generalizing w n vs with
  | nil =>
    cases here
    exact ⟨w,.done stream,World.unchanged w⟩
  | cons a rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases here with
    | more head rest =>
      obtain ⟨one,tail⟩ := Dense.next stream
      have bound := loaded (derived full ok.1) head
      obtain ⟨u,done,ex⟩ := body strict live full ok.1
      have keep : Preserves w.heap u.heap := fun _ _ node => (ex.2 _ _ node).1
      obtain ⟨t,sub,kept⟩ := ih (live.preserved ex) (rest.keep keep) (tail.keep keep) ok.2
      exact ⟨t,.next one bound done sub,World.append ex kept⟩

end JsProof.Test262.TemporalMonthCap

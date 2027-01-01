import Test262DynamicActiveRun
import FlowClassEvents
import FlowLinear
import FlowSeries

/-!
An unrecognized request blocks at validation. Explicit refusals produce
rejection messages. Each reply settles its own capability, preserving the
reaction queue and host notification list across sequence boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicActiveComposition
open DynamicActive (Argument Batch Request Tasks)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicActive (Reply Answer Host)

def response (host : Host) (r : Request) : Flow.Linear.Code Unit Reply :=
  let answer := fun a => Flow.Plan.done (Reply.mk r.id a)
  insist r.attributes.isEmpty <|
    .read fun _ =>
      match r.argument with
      | .literal _ =>
        match host with
        | .onlyEmpty => insist r.name.isEmpty (answer (.unavailable []))
        | .file path =>
          insist (decide (Modules.Parse.ascii r.name = some path)) (answer .namespaceObject)
      | .promise _ =>
        insist (decide (r.name = DynamicActive.Intrinsic.promiseText))
          (answer (.unavailable DynamicActive.Intrinsic.promiseText))

theorem response_eq (host : Host) (r : Request) :
    effect (response host r) () =
      (DynamicActive.respond host r).map (fun a => (Reply.mk r.id a,())) := by
  unfold response DynamicActive.respond
  dsimp only
  cases r.attributes.isEmpty with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,effect]
    have pass (f : Unit → Option Answer) : (guard (true = true) >>= f) = f () := rfl
    rw [pass]
    cases r.argument with
    | literal =>
      cases host with
      | onlyEmpty => cases r.name.isEmpty <;> rfl
      | file path =>
        by_cases h : Modules.Parse.ascii r.name = some path
        · simp only [h,decide_true]; rfl
        · simp only [h,decide_false]; rfl
    | promise =>
      by_cases h : r.name = DynamicActive.Intrinsic.promiseText
      · simp only [h,decide_true]; rfl
      · simp only [h,decide_false]; rfl

def prepare (host : Host) := Flow.Events.compile (response host)

theorem prepare_eq (host : Host) (rs : List Request) :
    effect (prepare host rs) () = (DynamicActive.prepare host rs).map (fun ms => (ms,())) := by
  unfold prepare
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [Flow.Events.compile,Flow.Linear.sequence,response_eq,DynamicActive.prepare]
    cases DynamicActive.respond host r with
    | none => rfl
    | some a =>
      change effect ((Flow.Events.compile (response host) rs).bind _) () = _
      rw [Flow.Linear.sequence,ih]
      cases DynamicActive.prepare host rs <;> rfl

def Prepared (host : Host) (rs : List Request) (ms : List Reply) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (prepare host rs) ())
    (Flow.VM.start (.done ms) ())

variable {host : Host} {rs more : List Request} {ms extra : List Reply}

theorem prepared_iff : Prepared host rs ms ↔ DynamicActive.prepare host rs = some ms := by
  rw [Prepared,Flow.Linear.trace_iff,prepare_eq]
  cases DynamicActive.prepare host rs with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

theorem Prepared.length (h : Prepared host rs ms) : ms.length = rs.length :=
  Flow.Events.length (Flow.VM.execution_iff.mp h)

theorem prepare_append : Prepared host (rs ++ more) ms ↔
    ∃ a b, Prepared host rs a ∧ Prepared host more b ∧ ms = a ++ b := by
  rw [Prepared,prepare,Flow.Events.trace_append]
  constructor
  · rintro ⟨a,⟨⟩,b,x,y,h⟩; exact ⟨a,b,x,y,h⟩
  · rintro ⟨a,b,x,y,h⟩; exact ⟨a,(),b,x,y,h⟩

def settle (m : Reply) : Flow.Linear.Code Tasks Unit :=
  .read fun t => fetch (t.settle m.id m.result) fun u => .write u (.done ())

def deliver := Flow.Series.compile settle

theorem deliver_eq (ms : List Reply) (s : Tasks) :
    effect (deliver ms) s = (DynamicActive.deliver s ms).map (Prod.mk ()) := by
  unfold deliver
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,settle,effect,DynamicActive.deliver]
    cases s.settle m.id m.result with
    | none => rfl
    | some t => exact ih t

def Delivered (s : Tasks) (ms : List Reply) (t : Tasks) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (deliver ms) s) (Flow.VM.start (.done ()) t)

variable {s t : Tasks}

theorem delivered_iff : Delivered s ms t ↔ DynamicActive.deliver s ms = some t := by
  rw [Delivered,Flow.Linear.trace_iff,deliver_eq]
  cases DynamicActive.deliver s ms with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

theorem deliver_append : Delivered s (ms ++ extra) t ↔
    ∃ u, Delivered s ms u ∧ Delivered u extra t := Flow.Series.trace_append

theorem Delivered.unique {u : Tasks} (h : Delivered s ms t) (k : Delivered s ms u) : t = u :=
  Option.some.inj ((delivered_iff.mp h).symm.trans (delivered_iff.mp k))

structure Finishes (e : DynamicSyntax.Expr) (messages : List Reply) (last : Tasks) : Prop where
  settled : Delivered (DynamicActive.ready e).tasks messages last
  quiet : last.queue = []
  identities : last.fresh = e.depth

theorem finishes_iff {e : DynamicSyntax.Expr} :
    Finishes e ms t ↔ DynamicActive.Finishes e ms t :=
  ⟨fun h => ⟨delivered_iff.mp h.settled,h.quiet,h.identities⟩,
   fun h => ⟨delivered_iff.mpr h.settled,h.quiet,h.identities⟩⟩

end JsProof.Test262.DynamicActiveComposition

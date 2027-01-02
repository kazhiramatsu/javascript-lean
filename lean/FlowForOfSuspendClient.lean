import FlowForOfSuspendStep
import FlowForOfProfile
import Test262ForOfSuspendClient

/-!
The caller sees every reply with its updated store. The comparison
program checks each requested counter and rejects different lengths
before a partial trace could be mistaken for the entire iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfSuspendComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Scalar Pull Cursor)
open ForOf.Suspend (Marks Place Event Control)
variable {p : Script} {s t : World} {out : Pull}
open ForOf.Suspend (Reply Client Request Probe)
variable {qs : List Request} {replies : List Reply}

def drive (p : Script) : Nat → Code World (List Reply)
  | 0 => .done []
  | n+1 => (resume p).bind fun v => .read fun s =>
      (drive p n).bind fun rest => .done ((v,s)::rest)

def after (s : World) (rs : List Reply) : World :=
  rs.foldl (fun _ r => r.2) s

theorem drive_eq (p : Script) (n : Nat) (s : World) :
    effect (drive p n) s =
      some (ForOf.Suspend.drive p n s,after s (ForOf.Suspend.drive p n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [drive,sequence,resume_eq,ForOf.Suspend.drive]
    dsimp only [Bind.bind,Option.bind,effect]
    rw [sequence,ih]; rfl

theorem drive_iff {n : Nat} :
    Trace (drive p n) s replies t ↔
      ForOf.Suspend.drive p n s = replies ∧ after s replies = t := by
  rw [Trace,trace_iff,drive_eq,Option.some.injEq,Prod.mk.injEq]
  exact and_congr_right fun eq => by rw [eq]

def evaluate (c : Client) : Query.Op (List Reply) :=
  (isolate c.code.start (drive c.code c.requests.length)).bind fun r => .done r.1

theorem evaluated (c : Client) (rs : List Reply) :
    Trace (evaluate c) () rs () ↔ c.eval = some rs := by
  rw [Trace,Query.trace,evaluate,Query.bind,Query.run,drive_eq]; rfl

def checkMarks (s : World) (q : Request) : Query.Op Unit :=
  insist (q.i.agrees s.marks.i) (insist (q.j.agrees s.marks.j)
    (insist (q.k.agrees s.marks.k) (match q.l with
      | none => .done ()
      | some v => insist (v.agrees s.marks.l) (.done ()))))

theorem marks_iff (s : World) (q : Request) :
    Query.eval (checkMarks s q) = some () ↔ q.agrees s = true := by
  rw [checkMarks,Query.require_iff,Query.require_iff,Query.require_iff,
    Request.agrees,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,and_assoc,and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  cases q.l with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some v =>
    rw [Query.require_iff]
    exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

def compare : List Request → List Reply → Query.Op Unit
  | [],[] => .done ()
  | q::more,(_,s)::tail => (checkMarks s q).bind fun _ => compare more tail
  | _,_ => insist false (.done ())

theorem compare_iff :
    Query.eval (compare qs replies) = some () ↔ ForOf.Suspend.compare qs replies = true := by
  induction qs generalizing replies with
  | nil =>
    cases replies with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | cons q qs ih =>
    cases replies with
    | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
    | cons r rs =>
      obtain ⟨o,t⟩ := r
      rw [compare,Query.then_iff,marks_iff,ih,ForOf.Suspend.compare,Bool.and_eq_true]

theorem history_iff :
    Trace (drive p qs.length) s replies t ∧ Trace (compare qs replies) () () () ↔
    ForOf.Suspend.History p s qs replies ∧ after s replies = t := by
  rw [drive_iff,Trace,Query.trace,compare_iff,← ForOf.Suspend.histories]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

def observe (c : Client) (rs : List Reply) : Query.Op Unit :=
  insist (decide (c.requests.length = (ForOf.Suspend.remaining c.code c.code.start.status).length+1))
    (compare c.requests rs)

theorem observed (c : Client) (rs : List Reply) :
    Trace (observe c rs) () () () ↔ c.valid rs = true := by
  rw [Trace,Query.trace,observe,Query.require_iff,compare_iff,Client.valid,Bool.and_eq_true]

end JsProof.Test262.ForOfSuspendComposition

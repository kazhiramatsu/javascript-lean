import Test262AsyncGeneratorDrainDelivery

/-!
A constructor getter may attach a next handler before throwing.
The return promise is rejected first. Its handler can only be
attached after return gives the caller that promise. The inner next
handler is therefore already ahead of the late rejection handler.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (ended)
open PromiseSpec (Machine Represents Segment Action Command)
variable {K : Type}

theorem written {m : Machine K} {i ks r} :
    (commit m i ks r).slot i = some (.settled (r.result i)) := by
  change (if i = i then some (.settled (r.result i)) else m.slot i) = _
  rw [ite_eq_left rfl]

def later (m : Machine K) (i : Nat) (reason : Async.Value) (j : Nat)
    (ks : List K) (late : K) : Machine K :=
  let b := commit (commit m i [] (.reject reason)) j ks ended
  {b with queue := b.queue ++ [(late,.rejected reason)], tracked := fun n => n ≠ i ∧ b.tracked n}

def abruptOps (i : Nat) (reason : Async.Value) (j : Nat) (late : K) : List (Command K) :=
  [.settle i (.rejected reason),.settle j (ended.result j),.on i late]

theorem later_segment {m : Machine K} {i j ks} (ne : i ≠ j)
    (a : m.slot i = some (.pending [])) (b : m.slot j = some (.pending ks))
    (reason : Async.Value) (late : K) :
    Segment m (abruptOps i reason j late) (later m i reason j ks late) := by
  let x := commit m i [] (.reject reason)
  let y := commit x j ks ended
  have ax : Action m (.settle i (.rejected reason)) x := .first a rfl
  have live : x.slot j = some (.pending ks) := (unaffected (Ne.symm ne)).trans b
  have byStep : Action x (.settle j (ended.result j)) y := .first live (ended.supported j)
  have settled : y.slot i = some (.settled (.rejected reason)) := (unaffected ne).trans written
  exact .cons ax (.cons byStep (.cons (.ready settled late) (.nil _)))

theorem later_jobs {m : Machine K} {i j ks reason late} :
    (later m i reason j ks late).queue =
      m.queue ++ ks.map (fun k => (k,ended.result j)) ++ [(late,.rejected reason)] := by
  change m.queue ++ [] ++ _ ++ _ = _
  rw [List.append_nil]

theorem later_handled {m : Machine K} {i j ks reason late} :
    ¬(later m i reason j ks late).tracked i := fun h => h.1 rfl

theorem observed_later {s : Async.State K} {m : Machine K} {i j ks}
    (rep : Represents s m) (ne : i ≠ j)
    (a : m.slot i = some (.pending [])) (b : m.slot j = some (.pending ks))
    (reason : Async.Value) (late : K) :
    ∃ t, AsyncEdge.issue s (abruptOps i reason j late) = some t ∧
      t.queue = s.queue ++ ks.map (fun k => (k,ended.result j)) ++ [(late,.rejected reason)] ∧
      t.lookup i = some (.settled (.rejected reason)) ∧
      t.lookup j = some (.settled (ended.result j)) ∧ i ∉ t.unhandled := by
  obtain ⟨t,exec,ok⟩ := (later_segment ne a b reason late).execute rep
  refine ⟨t,exec,?_,?_,?_,?_⟩
  · rw [ok.fifo,rep.fifo,later_jobs]
  · rw [ok.cells]
    exact (unaffected (ks := ks) ne).trans written
  · rw [ok.cells]
    exact written (ks := ks)
  · intro bad
    exact later_handled ((ok.tracker i).mp bad)

end JsProof.Test262.AsyncGeneratorDrain

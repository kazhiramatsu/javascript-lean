import Test262AsyncYieldIdentifierRead
import Test262AsyncYieldIdentifierPost

/-!
Source-bound, sloppy-only Script profiles for the identifier yield inside ordinary function bodies nested in generators. Completion monitoring is mandatory only for the asynchronous client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
def Accept (asyn : Bool) (p : Program) : Prop :=
  p.asynchronous = asyn ∧
  match asyn with
  | true => (driver p).Passes
  | false => Observed p

def check (asyn : Bool) (p : Program) : Bool :=
  decide (p.asynchronous = asyn) &&
  if asyn then (driver p).check (budget p) else sync p

theorem check_iff {asyn : Bool} {p : Program} : check asyn p = true ↔ Accept asyn p := by
  unfold Accept
  rw [check,Bool.and_eq_true,decide_eq_true_iff]
  cases asyn with
  | false =>
    exact and_congr_right fun _ => sync_iff p
  | true =>
    constructor
    · intro h
      exact ⟨h.1,AsyncEdge.Driver.checked h.2⟩
    · rintro ⟨flag,s,js,t,h⟩
      refine ⟨flag,?_⟩
      have eq := (exact_fuel h (budget p)).mpr (Nat.le_refl _)
      change (driver p).check (budget p) = true
      rw [AsyncEdge.Driver.check,eq,Option.any_some]
      exact decide_eq_true h.accepted

theorem launch_count {p : Program} {s : State} {ops : Ops} (h : launch p = some (s,ops)) :
    s.here.count = 1 ∧ p.calls = 1 := by
  unfold launch at h
  obtain ⟨⟨st,op⟩,step,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,g,eq⟩ := AsyncEdge.bind_some h
  cases eq
  have ok := AsyncEdge.guard_true g
  rw [Bool.and_eq_true] at ok
  suffices count : s.here.count = 1 from
    ⟨count,(of_decide_eq_true ok.2).symm.trans count⟩
  unfold initial at step
  cases e : p.body <;> rw [e] at step <;> cases step <;> rfl

def Pass (asyn : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧ Accept asyn p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {asyn}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check asyn p = true) : Pass asyn (script false src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens false,read,check_iff.mp ok⟩

theorem Pass.replay {asyn source} (h : Pass asyn source) :
    ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧ check asyn p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ok⟩

theorem Pass.immediate {source} (h : Pass false source) :
    ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧
      p.asynchronous = false ∧
      drive p.body.initial [] p.body.inputs = some (p.body.final,p.body.outputs) ∧
      compareSync p p.body.final p.body.outputs = true ∧ p.calls = 1 := by
  obtain ⟨ts,p,lex,read,mode,run⟩ := h
  exact ⟨ts,p,lex,read,mode,complete p.body,observation run⟩

theorem Pass.fifo {source} (h : Pass true source) :
    ∃ ts p s js t, LexedWith lexAll false source ts ∧ parse ts = some p ∧
      p.asynchronous = true ∧ Executed p s js t ∧
      s.data.here.count = 1 ∧ p.calls = 1 ∧
      (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      (∀ fuel, (driver p).run fuel = some t ↔ budget p ≤ fuel) ∧
      t.data.here = p.body.final ∧ t.data.emitted = p.body.outputs ∧
      js.map mark = order p.body ∧ t.data.done = [undef] ∧
      t.data.accepted = clients p.body ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  obtain ⟨ts,p,lex,read,mode,s,js,t,run⟩ := h
  obtain ⟨_,init⟩ := (AsyncEdge.sent run.start).1
  obtain ⟨count,calls⟩ := launch_count init
  exact ⟨ts,p,s,js,t,lex,read,mode,run,count,calls,run.queue,exact_fuel run,execution run⟩

end JsProof.Test262.AsyncYieldIdentifier

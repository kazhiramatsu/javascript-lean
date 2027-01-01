import FlowAsyncYieldStarMachine

/-! Quantify over all entry states. No arbitrary placeholder for
    an uninitialized iterator record enters the file certificate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


def Success (p : AsyncYieldStar.Program) : Prop :=
  ∃ s js t, ∀ w, Trace w p s js t

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncYieldStar.lexAll strict effective ts ∧
    AsyncYieldStar.parse ts = some p ∧ Success p

variable {p : AsyncYieldStar.Program} {s t w : World} {js : List Job}
  {strict : Bool} {effective : String}

theorem Trace.unique {s' t' w' : World} {ks : List Job}
    (one : Trace w p s js t) (two : Trace w' p s' ks t') : s = s' ∧ js = ks ∧ t = t' :=
  (execution_iff.mp one).unique (execution_iff.mp two)

theorem Trace.minimum (h : Trace w p s js t) (fuel : Nat) :
    p.replay fuel = some t ↔ js.length ≤ fuel := by
  have post := execution_iff.mp h
  rw [post.minimum,← post.ordered,List.length_map]

theorem Trace.length (h : Trace w p s js t) :
    js.length = match p.setup.method with
      | .next => 9
      | .raise => if p.setup.asyncMode then 12 else 13
      | .leave => if p.setup.asyncMode then 13 else 14 := by
  rw [← List.length_map (f := AsyncYieldStar.label), (execution_iff.mp h).ordered]
  exact AsyncYieldStar.schedule_length _ _

theorem success_iff : Success p ↔ p.Passes := by
  constructor
  · rintro ⟨s,js,t,run⟩; exact (execution_iff.mp (run s)).passes
  · intro ok
    obtain ⟨s,t,js,proof⟩ := ok.evidence
    exact ⟨s,js,t,fun _ => execution_iff.mpr proof⟩

theorem checked : p.check = true ↔ Success p :=
  AsyncYieldStar.Program.check_iff.trans success_iff.symm

theorem pass_iff : Pass strict effective ↔ AsyncYieldStar.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parsed,h⟩; exact ⟨ts,p,lex,parsed,success_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,h⟩; exact ⟨ts,p,lex,parsed,success_iff.mpr h⟩

theorem pass {header body source : String} {ts : AsyncYieldStar.Tokens}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncYieldStar.lexAll body = .ok ts)
    (parsed : AsyncYieldStar.parse ts = some p)
    (ok : p.check = true) (mode : Bool) : Pass mode (script mode source) :=
  ⟨ts,p,lexedWith AsyncYieldStar.lexAll bind comment tokens mode,parsed,checked.mp ok⟩

theorem Pass.effects (h : Pass strict effective) :
    ∃ ts p s js t, LexedWith AsyncYieldStar.lexAll strict effective ts ∧
      AsyncYieldStar.parse ts = some p ∧ (∀ w, Trace w p s js t) ∧
      AsyncYieldStar.Post p s t js := by
  obtain ⟨ts,p,lex,parsed,s,js,t,ran⟩ := h
  exact ⟨ts,p,s,js,t,lex,parsed,ran,execution_iff.mp (ran s)⟩

end JsProof.Test262.AsyncYieldStarComposition

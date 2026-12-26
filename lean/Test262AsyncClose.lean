
import Test262AsyncClosePost
import Test262AsyncCloseRead

/- The accepted judgement observes the script, the actual settled promise,
   the final heap, every recorded receiver and the complete job derivation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose

def World.outcome (s : World) : Option Async.Outcome := do
  let .settled result ← s.tasks.lookup 0 | none
  return result

def World.agrees (s : World) (p : Program) : Bool :=
  match s.result with
  | none => false
  | some exit =>
    match Exit.result exit with
    | none => false
    | some r =>
      decide (s.h = initial p (after p.property {})) &&
      decide (expected p.body p.property = some exit) &&
      decide (s.outcome = some r) && p.expected.matches r

def Post (p : Program) (s : World) : Prop :=
  s.h = initial p (after p.property {}) ∧
  ∃ exit r, s.result = some exit ∧ expected p.body p.property = some exit ∧
    Exit.result exit = some r ∧ s.outcome = some r ∧ p.expected.matches r = true

theorem agrees_iff (p : Program) (s : World) : s.agrees p = true ↔ Post p s := by
  constructor
  · intro h
    unfold World.agrees at h
    cases out : s.result with
    | none => rw [out] at h; cases h
    | some x =>
      rw [out] at h
      dsimp only at h
      cases result : Exit.result x with
      | none => rw [result] at h; cases h
      | some r =>
        rw [result] at h
        change (_ && _ && _ && p.expected.matches r) = true at h
        rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
            decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at h
        exact ⟨h.1.1.1,x,r,out,h.1.1.2,result,h.1.2,h.2⟩
  · rintro ⟨heap,x,r,out,pred,result,observed,ok⟩
    unfold World.agrees
    rw [out]
    dsimp only
    rw [result]
    change (_ && _ && _ && p.expected.matches r) = true
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨⟨⟨heap,pred⟩,observed⟩,ok⟩

theorem Post.effects {p : Program} {s : World} (post : Post p s) :
    s.h.nodes = (initial p).nodes ∧
    s.h.extra.iterations = 1 ∧
    s.h.extra.writes = (if p.property.writes then 1 else 0) ∧
    s.h.extra.calls = (after p.property {}).calls := by
  rw [post.1]
  refine ⟨rfl,?_,?_,rfl⟩
  · change (after p.property {}).iterations = 1
    cases p.property <;> rfl
  · change (after p.property {}).writes = _
    cases p.property <;> rfl

theorem host_iff (s : World) :
    s.verdict = .complete ↔ s.tasks.queue = [] ∧ Async.Accepted .normal s.observed := by
  unfold World.verdict
  cases s.tasks.queue with
  | nil =>
    exact ⟨fun h => ⟨rfl,(Async.verdict_iff _ _).mp h⟩,fun h => (Async.verdict_iff _ _).mpr h.2⟩
  | cons _ _ =>
    constructor
    · intro h; cases h
    · intro h; cases h.1

def Program.check (p : Program) : Bool :=
  match p.run 4 with
  | none => false
  | some s => decide (s.verdict = .complete) && s.agrees p

def Program.Passes (p : Program) : Prop :=
  ∃ first history last, launch p = some first ∧ Reactions.Runs (engine p) first history last ∧
    Async.Accepted .normal last.observed ∧ Post p last

theorem Program.sound {p : Program} {n t} (h : p.run n = some t) :
    ∃ first history, launch p = some first ∧ Reactions.Runs (engine p) first history t ∧
      history.length ≤ n := by
  unfold run at h
  cases start : launch p with
  | none => rw [start] at h; cases h
  | some first =>
    rw [start] at h
    obtain ⟨history,steps,budget⟩ := Reactions.Engine.sound
      (eng := engine p) (s := first) (n := n) h
    exact ⟨first,history,rfl,steps,budget⟩

theorem Program.checked {p : Program} (ok : p.check = true) : p.Passes := by
  unfold check at ok
  cases run : p.run 4 with
  | none => rw [run] at ok; cases ok
  | some last =>
    rw [run] at ok
    obtain ⟨first,history,start,steps,_⟩ := Program.sound run
    change (_ && last.agrees p) = true at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨good,agrees⟩ := ok
    exact ⟨first,history,last,start,steps,((host_iff last).mp (of_decide_eq_true good)).2,
      (agrees_iff p last).mp agrees⟩

theorem Program.refute {p : Program} {n t} (run : p.run n = some t)
    (bad : t.verdict ≠ .complete) : ¬ p.Passes := by
  rintro ⟨first,history,last,start,steps,ok,_⟩
  obtain ⟨s,other,h,r,_⟩ := Program.sound run
  rw [start] at h
  cases h
  obtain ⟨_,rfl⟩ := r.deterministic steps
  exact bad ((host_iff t).mpr ⟨r.empty,ok⟩)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) := ⟨ts,p,lexedWith lexAll bind comment tokenized strict,
      parsed,Program.checked checked⟩

end JsProof.Test262.AsyncClose

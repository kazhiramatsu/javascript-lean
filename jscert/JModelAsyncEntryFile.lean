import JModelAsyncEntry

/-!
Read the initial prototype before applying the whole request list.
The result retains every caller-visible observation, with one fresh,
suspended object per request and the final store of the last request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorEntry
open Flow Flow.Linear AsyncMachine
open Test262.AsyncGenEnter
open Test262.GeneratorMeta (Store)

abbrev calls (g : Factory) (xs : List Source) := Events.compile (step g) xs

theorem calls_eq (g : Factory) (xs : List Source) (h : Store) :
    effect (calls g xs) h = applyAll g h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [calls,Events.compile,sequence,step_eq,applyAll]
    cases invoke g h x with
    | none => rfl
    | some pair =>
      obtain ⟨o,t⟩ := pair
      dsimp only [Option.bind_eq_bind]
      rw [Option.bind_some,Option.bind_some,sequence]
      dsimp only [Option.bind_eq_bind]
      unfold calls at ih
      rw [ih]
      cases applyAll g t xs with
      | none => rfl
      | some pair => cases pair; rfl

theorem append {g : Factory} {xs ys : List Source} {h t : Store} {log : List Observation} :
    Ends (calls g (xs ++ ys)) h log t ↔
      ∃ a u b, Ends (calls g xs) h a u ∧ Ends (calls g ys) u b t ∧ log = a ++ b :=
  Events.trace_append

abbrev Input := Test262.AsyncGenEnter.Program

def snapshot (p : Input) (h : Store) : Option Objects.ObjectId :=
  match p with
  | .timing .. => do
    let .object old ← saved h | none
    return old
  | .fallback .. => parentOfSaved h

theorem snapshot_eq (p : Input) : snapshot p p.fn.create = p.capture := by
  cases p <;> rfl

def plan (p : Input) : Code Store (List Observation) :=
  .read fun h => fetch (snapshot p h) fun ref =>
    (calls p.fn p.calls).bind fun xs => insist (xs.all (p.agrees ref)) (.done xs)

theorem plan_eq (p : Input) : effect (plan p) p.fn.create = p.evaluate := by
  rw [plan,effect,Linear.lookup,snapshot_eq,Test262.AsyncGenEnter.Program.evaluate,p.captured]
  dsimp only [Option.bind_eq_bind]
  rw [Option.bind_some,Option.bind_some,sequence,calls_eq]
  dsimp only [Option.bind_eq_bind]
  cases applyAll p.fn p.fn.create p.calls with
  | none => rfl
  | some pair =>
    obtain ⟨xs,t⟩ := pair
    rw [Option.bind_some,Option.bind_some,Linear.test]
    dsimp only [Option.bind_eq_bind]
    cases xs.all (p.agrees p.reference) <;> rfl

variable {p : Input} {xs : List Observation} {t : Store}

theorem history : Ends (plan p) p.fn.create xs t ↔ Test262.AsyncGenEnter.History p xs t := by
  rw [relation,runs_iff,plan_eq,evaluate_iff]

theorem retained (h : Ends (plan p) p.fn.create xs t) :
    xs.length = p.count ∧ 0 < xs.length ∧ (xs.map Observation.id).Nodup ∧
    t.nodes.length = p.fn.create.nodes.length + p.count ∧
    ∀ x ∈ xs, t.node x.id = some (instanceObject p.fn.defaultProto) ∧
      x.parent = p.fn.defaultProto ∧ x.suspension = initial p.fn.family := by
  have tr := history.mp h
  have n := tr.length.1.trans p.calls_count
  refine ⟨n,n.symm ▸ p.nonempty,tr.unique,?_,?_⟩
  · rw [tr.length.2,p.calls_count]
  · intro x hit
    have parent := tr.fallback p.reset hit
    obtain ⟨node,suspended⟩ := tr.retained hit
    rw [parent] at node
    exact ⟨node,parent,suspended⟩

theorem file {W Q R : Type} {sys : System W Q R} {w : W}
    {profile : Profile} {strict : Bool} {source : String} :
    Pass profile strict source ↔ Accepted sys w lexAll parse strict source (fun p =>
      p.profile = profile ∧ ∃ xs t, Ends (Cell.right.embed (plan p)) (w,p.fn.create) xs (w,t)) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,xs,t,lex,parsed,mode,h⟩
    exact ⟨ts,p,lex,parsed,mode,xs,t,preserved.mpr ⟨rfl,history.mpr h⟩⟩
  · rintro ⟨ts,p,lex,parsed,mode,xs,t,h⟩
    exact ⟨ts,p,xs,t,lex,parsed,mode,history.mp (preserved.mp h).2⟩

end JsProof.JSCert.Registered.GeneratorEntry

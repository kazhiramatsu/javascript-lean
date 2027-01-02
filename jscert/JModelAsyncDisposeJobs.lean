import JModelAsyncDisposeRequest

/-!
The promise scheduler handles fulfillment and rejection in separate
branches. Forwarding settles both the destination and the otherwise
unused carrier. Error approval and client assertions are recorded
before their respective continuations can run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Disposal
open Test262 AsyncDispose
open GeneratorMeta (V key)
open Flow.Linear (Code effect insist)
open AsyncDelivery (commit committed through)

abbrev Job := Async.Job Reaction

def react (p : Plan) (want : List V) (job : Job) : Code World Unit :=
  .read fun s =>
  match job with
  | (.unwrap dst,out) => commit (settle s dst (project out))
  | (.forward dst unused,out) =>
    AsyncDelivery.proceed (settle s dst out) fun t => commit (settle t unused success)
  | (.install src dst,.fulfilled (.scalar .undef)) =>
    let (unused,t) := reserve s
    .write t <| commit (subscribe t src (.forward dst unused))
  | (.checkError checked,.rejected (.object reason)) =>
    insist (decide (getValue s reason (key "constructor") = some (.object catchCtor))) <|
    .write {s with extra:={s.extra with approvals:=s.extra.approvals ++ [reason]}} <|
    .read fun t => commit (settle t checked success)
  | (.resume main,.fulfilled (.scalar .undef)) =>
    let values := observed p s.extra
    insist (decide (values = want)) <|
    .write {s with extra:={s.extra with assertions:=s.extra.assertions ++ values}} <|
    .read fun t => commit (settle t main success)
  | (.done unused,.fulfilled (.scalar .undef)) =>
    .write {s with extra:={s.extra with reports:=s.extra.reports ++ [[]]}} <|
    .read fun t => commit (settle t unused success)
  | _ => .blocked "unexpected disposal job"

theorem reacted (p : Plan) (want : List V) (job : Job) (s : World) :
    effect (react p want job) s = (fire p want s job).map (Prod.mk ()) := by
  have test (q : Prop) [Decidable q] : (guard (decide q) : Option Unit) = guard q := by
    by_cases hy : q <;> simp only [guard,hy,decide_true,decide_false,ite_true,
      Bool.false_eq_true,ite_false]
  rw [react,effect]
  obtain ⟨k,out⟩ := job
  cases k with
  | unwrap => exact committed _ _
  | forward =>
    dsimp only [fire]
    rw [through]
    apply AsyncDelivery.chain
    intro t
    exact committed _ _
  | checkError dst =>
    cases out with
    | fulfilled => rfl
    | rejected x =>
      cases x with
      | object id =>
        dsimp only [fire]
        rw [Flow.Linear.test,test]
        apply AsyncDelivery.chain
        intro
        rw [effect,effect,committed]
        rfl
      | _ => rfl
  | install | resume | done =>
    cases out with
    | rejected => rfl
    | fulfilled x =>
      cases x with
      | object | promise | testError => rfl
      | scalar val =>
        cases val <;> first | rfl | skip
        dsimp only [fire]
        first
        | rw [effect,committed]; rfl
        | rw [effect,effect,committed]; rfl
        | rw [Flow.Linear.test,test]
          apply AsyncDelivery.chain
          intro
          rw [effect,effect,committed]
          rfl

def fifo (p : Plan) (want : List V) :=
  AsyncDelivery.engine (fun s : World => s.extra.tasks.queue) pop (fire p want)

def processor (p : Plan) (want : List V) : LinearJobs.Processor World Job :=
  AsyncBatch.processor (fifo p want) (react p want) (reacted p want)

theorem drained_iff {p : Plan} {want : List V} {s t : World} :
    Drained p want s t ↔ ∃ js, Reactions.Runs (fifo p want) s js t := by
  constructor
  · intro h
    induction h with
    | empty stopped => exact ⟨[],.idle stopped⟩
    | step first ran _ ih =>
      obtain ⟨tail,more⟩ := ih
      exact ⟨_,AsyncDelivery.received first ran more⟩
  · rintro ⟨_,h⟩
    induction h with
    | idle empty => exact .empty empty
    | next first handler _ ih =>
      obtain ⟨head,step⟩ := AsyncDelivery.unpack first handler
      exact .step head step ih

end JsProof.JSCert.Registered.Disposal

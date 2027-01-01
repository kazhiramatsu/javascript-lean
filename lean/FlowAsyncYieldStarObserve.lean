import FlowAsyncYieldStarContinue

/-! Read log claims left to right, stopping on the first failure. A
    successful nested submission precedes settlement of the observer
    promise. An observed failure instead rejects its child. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)

open AsyncYieldStar (Claim query same checkClaims result)

def claims (s : Setup) (reply : Reply) : List Claim → Code Bool
  | [] => .done true
  | c :: rest => data fun d => fetch (query s d.heap reply c.query) fun actual =>
    if same actual c.expected then claims s reply rest else .done false

def observe (p : AsyncYieldStar.Program) (fresh req child : Nat)
    (v : Async.Value) : Code Commands :=
  data fun d =>
    fetch d.active fun a => fetch a.received fun reply =>
      demand (req = a.req ∧ v = result req) <|
        (claims p.setup reply a.round.tests).bind fun passed =>
          let done := AsyncYieldStar.Op.settle child Async.unitResult
          store {d with active := none} <|
            if !passed then
              data fun clear => store {clear with claims := false} <|
                .done [.settle child (.rejected (.testError req))]
            else match a.later with
              | [] => .done [done]
              | r :: rest =>
                (submit p fresh r rest).bind fun ops => .done (ops ++ [done])

def finish (child : Nat) (paired : Bool) (reply : Async.Outcome) : Code Commands :=
  data fun d =>
    let report := fun v => store {d with signals := d.signals ++ [v]} <|
      Flow.Plan.done [AsyncYieldStar.Op.settle child Async.unitResult]
    match reply with
    | .fulfilled v => if paired then report v else .done [.settle child reply]
    | .rejected e => report e

variable {m : System} {d : Data} {p : AsyncYieldStar.Program}

theorem claims_exact (s : Setup) (reply : Reply) (cs : List Claim) :
    Yields m (claims s reply cs) d (do return (d,← checkClaims s d.heap reply cs)) := by
  induction cs with
  | nil => exact Yields.done
  | cons c cs ih =>
    rw [claims,checkClaims]
    apply Yields.data
    cases query s d.heap reply c.query with
    | none => exact Yields.fail
    | some v =>
      dsimp only [fetch,Bind.bind,Option.bind]
      cases same v c.expected
      · exact Yields.done
      · exact ih

theorem passed_claims {s : Setup} {reply : Reply} {cs : List Claim}
    {q : Tasks} {t : World} (run : Runs m (claims s reply cs) ⟨d,q⟩ true t) :
    ∀ c ∈ cs, query s d.heap reply c.query = some c.expected := by
  have eq := ((claims_exact _ _ _).mp run).1
  obtain ⟨passed,ok,last⟩ := AsyncEdge.bind_some eq
  cases last
  exact AsyncYieldStar.claims_correct _ _ _ _ ok

theorem Yields.afterRead {A B : Type} {x : Code A} {k : A → Code B}
    {o : Option A} {f : A → Option (Data × B)}
    (read : Yields m x d (do return (d,← o))) (tail : ∀ a, Yields m (k a) d (f a)) :
    Yields m (x.bind k) d (o >>= f) := by
  intro q t b
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,⟨u,r⟩,head,rest⟩
    obtain ⟨eq,same⟩ := read.mp head
    obtain ⟨_,got,done⟩ := AsyncEdge.bind_some eq
    cases done
    change r = q at same
    cases same
    rw [got]
    exact (tail _).mp rest
  · cases eq : o with
    | none => rintro ⟨bad,_⟩; cases bad
    | some a =>
      rw [eq] at read
      exact fun h => ⟨a,⟨d,q⟩,read.mpr ⟨rfl,rfl⟩,(tail a).mpr h⟩

theorem observe_exact (fresh req child : Nat) (v : Async.Value) :
    Yields m (observe p fresh req child v) d (AsyncYieldStar.observe p d fresh req child v) := by
  apply Yields.data
  unfold AsyncYieldStar.observe
  apply Yields.fetch
  intro a
  apply Yields.fetch
  intro reply
  apply Yields.demand
  intro matched
  apply Yields.afterRead (claims_exact _ _ _)
  intro passed
  apply Yields.store
  dsimp only
  cases passed with
  | false =>
    rw [ite_eq_left (show (!false) = true from rfl)]
    apply Yields.data
    exact Yields.store Yields.done
  | true =>
    cases a.later with
    | nil => exact Yields.done
    | cons =>
      apply Yields.bind (submit_exact _ _ _)
      exact fun _ _ => Yields.done

theorem finish_exact (child : Nat) (paired : Bool) (reply : Async.Outcome) :
    Yields m (finish child paired reply) d (AsyncYieldStar.finish d child paired reply) := by
  apply Yields.data
  cases reply <;> cases paired <;> first | exact Yields.done | exact Yields.store Yields.done

end JsProof.Test262.AsyncYieldStarComposition

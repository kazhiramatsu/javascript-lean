import FlowAsyncConstructSource

/-!
An empty generator resolves its first request immediately. A yield
registers an await and a second request before either observer runs.
The syntax-error branch checks synchronous and delayed channels before
queue processing begins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open AsyncGeneratorRequests (Buffer ended)

def enter (code : Body) (inputs : List Datum) : Code World First :=
  (isolate literal.2 (first code inputs)).bind fun result => .done result.1

theorem enter_eq (code inputs w) :
    effect (enter code inputs) w = (firstStep code inputs).map (fun x => (x,w)) := by
  rw [enter,Flow.Linear.sequence,Flow.Linear.isolate_eq,← first_eq]
  cases effect (first code inputs) literal.2 <;> rfl

def client (a : Call) : Code World Batch :=
  (construct a.entry a.strings).bind fun
    | .executable code =>
      .read fun _ =>
        let waiting := ({} : Buffer).push 0
        (enter code a.inputs).bind fun step =>
          match step,a.first with
          | .complete,none =>
            .done ({queue := waiting.reply 0 ended []},
              .alloc :: .settle 0 (ended.result 0) :: checkResult 0 1 true)
          | .produce v,some _ =>
            .done ({queue := waiting.push 4},
              [.alloc,.alloc,.settle 1 (.fulfilled (.scalar v)),.on 1 .yieldValue] ++
              checkResult 0 2 false ++ [.alloc] ++ checkResult 4 5 true)
          | _,_ => .blocked "unexpected number of requests"
    | _ => .blocked "function body cannot be invoked"

theorem client_eq (a w) : effect (client a) w = (begin a).map (fun out => (out,w)) := by
  rw [client,Flow.Linear.sequence,construct_eq,begin]
  rcases create a.entry a.strings with _|(code|_|_|_) <;> try rfl
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [effect,Flow.Linear.sequence,enter_eq]
  rcases firstStep code a.inputs with _|(_|_) <;> cases a.first <;> rfl

def launch : Client → Code World Batch
  | .invoke c => client c
  | .early e =>
    (restrict e).bind fun _ =>
      let r := AsyncGeneratorQueue.Response.reject (.object 3)
      .done ({queue := (({} : Buffer).push 0).reply 0 r [],checks := [throwsCorrect]},
        [.alloc,.settle 0 (r.result 0),.alloc,.on 0 .rejection,.alloc,.on 1 (.report 2)])

theorem launch_eq (p w) :
    effect (launch p) w = (start p).map (fun out => (out,w)) := by
  cases p with
  | invoke => exact client_eq _ _
  | early e =>
    rw [launch,Flow.Linear.sequence,restrict_eq,start]
    cases attempt e <;> rfl

theorem launch_iff {p w a ops u} :
    Runs machine (launch p) w (a,ops) u ↔ Initial p a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,launch_eq,← initial_iff]
  cases start p with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

end JsProof.Test262.AsyncConstructComposition

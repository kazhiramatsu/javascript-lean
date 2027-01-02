import FlowKeyedInsertionReturn

/-!
Join receiver validation, weak key and callback checks, lookup and
insertion. The detailed plan retains the rejection or update phase
for observers. Expression evaluation can project it to the completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertion
open Objects Flow.Linear
open Objects.Keyed (Table)
open Objects.Keyed.Insert (Methods Owner Request Response Phase Decision)
open KeyedGate (Trace)
variable {S : Type} {s t : S} {ops : Methods S}
  {q : Request} {i : ObjectId} {o : Owner} {xs : Table} {k v : Objects.Value}
  {r : Response S}


variable {call : Call S}

def invoke (ops : Methods S) (call : Call S) (q : Request) : Code S Result :=
  (target ops q.owner q.receiver).bind fun
    | none => .done (.rejected .receiver,.typeError)
    | some (i,xs) => (check ops q).bind fun
      | .fail why => .done (.rejected why,.typeError)
      | .use k =>
        match Keyed.lookup k xs with
        | some v => .done (.hit,.normal v)
        | none => missing ops call q i xs k

theorem invoke_eq (valid : Models call ops) (q : Request) (s : S) :
    effect (invoke ops call q) s = (Keyed.Insert.run ops s q).map splitResult := by
  rw [invoke,Flow.Linear.sequence,target_eq,Keyed.Insert.run]
  cases Keyed.Insert.locate ops s q.owner q.receiver with
  | none => rfl
  | some pair =>
    rcases pair with ⟨i,xs⟩
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,check_eq]
    cases Keyed.Insert.validate ops s q with
    | fail => rfl
    | use k =>
      dsimp only [Bind.bind,Option.bind]
      cases Keyed.lookup k xs with
      | some => rfl
      | none => exact missing_eq valid ..

theorem invoke_iff (valid : Models call ops) :
    Trace (invoke ops call q) s (r.phase,r.result) r.store ↔
    Keyed.Insert.Executes ops s q r := by
  rw [Trace,trace_iff,invoke_eq valid,← Keyed.Insert.run_iff]
  exact split_iff

def answer (ops : Methods S) (call : Call S) (q : Request) :
    Code S (Objects.Completion Objects.Value) :=
  (invoke ops call q).bind fun r => .done r.2

theorem answer_eq (valid : Models call ops) (q : Request) (s : S) :
    effect (answer ops call q) s =
      (Keyed.Insert.run ops s q >>= fun r => some (r.result,r.store)) := by
  rw [answer,Flow.Linear.sequence,invoke_eq valid]
  cases Keyed.Insert.run ops s q <;> rfl

theorem answer_iff (valid : Models call ops) {completion : Objects.Completion Objects.Value} :
    Trace (answer ops call q) s completion t ↔
      ∃ phase, Keyed.Insert.Executes ops s q ⟨phase,completion,t⟩ := by
  rw [answer,KeyedSchedule.joined]
  constructor
  · rintro ⟨⟨phase,result⟩,u,seen,last⟩
    obtain ⟨eq,rfl⟩ := KeyedSchedule.finish.mp last
    cases eq
    exact ⟨phase,(invoke_iff valid).mp seen⟩
  · rintro ⟨phase,exec⟩
    exact ⟨_,_,(invoke_iff valid).mpr exec,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.KeyedInsertion

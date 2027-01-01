import FlowLinearIsolate

/-!
Pure queries can run a private program with a local store and return its
complete result. Their bind equation preserves blocking and source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Query

variable {A B W : Type}

abbrev Op (A : Type) := Code Unit A

def eval (x : Op A) : Option A := (effect x ()).map Prod.fst

theorem result (x : Op A) : effect x () = (eval x).map (fun a => (a,())) := by
  unfold eval
  cases effect x () with
  | none => rfl
  | some p => cases p; rfl

theorem bind (x : Op A) (k : A → Op B) :
    eval (x.bind k) = (eval x >>= fun a => eval (k a)) := by
  unfold eval
  rw [sequence]
  cases effect x () with
  | none => rfl
  | some p => obtain ⟨_,⟨⟩⟩ := p; rfl

theorem lookup (v : Option A) (k : A → Op B) :
    eval (fetch v k) = (v >>= fun a => eval (k a)) := by cases v <;> rfl

theorem read (v : Option A) : eval (fetch v .done) = v := by cases v <;> rfl

theorem test (ok : Bool) (x : Op A) :
    eval (insist ok x) = ((guard ok : Option Unit) >>= fun _ => eval x) := by
  cases ok <;> rfl

theorem run (w : W) (x : Code W A) : eval (isolate w x) = effect x w := by
  rw [eval,isolate_eq]
  cases effect x w <;> rfl

theorem trace {x : Op A} {a : A} :
    VM.Trace expansion (VM.start x ()) (VM.start (.done a) ()) ↔ eval x = some a := by
  rw [trace_iff,result]
  cases eval x with
  | none => constructor <;> intro h <;> cases h
  | some _ => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Flow.Linear.Query

import FlowClassConcatVisit

/-! Concat starts with species allocation, then processes the receiver
    itself followed by the arguments. A failed action keeps its exact heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ConcatSchedule
open Objects
open Objects.ArrayConcat (Ops Chunk)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def invoke (m : Methods S Q R) (mode : Budget) (v : Objects.Value)
    (args : List Objects.Value) (limit : Nat) : Code S Q R Objects.Value :=
  next (beginCall m v) fun pair => walk m mode pair.2 limit 0 (.object pair.1 :: args)

theorem invoke_iff (ok : Models sys m ops) (v args limit) :
    Implements sys (invoke m .reserve v args limit)
      (fun h => ArrayConcat.invoke ops h v args limit) :=
  chain (begin_iff ok v) fun p => reserved ok p.2 limit 0 (.object p.1 :: args)

theorem request_iff (ok : Models sys m ops) (v args limit) :
    Implements sys (invoke m .stream v args limit)
      (fun h => ArrayConcat.request ops h v args limit) :=
  chain (begin_iff ok v) fun p => streamed ok p.2 limit 0 (.object p.1 :: args)

variable {v : Objects.Value} {xs : List Objects.Value}
  {target n limit : Nat} {h t : Heap S} {out : Objects.Completion Objects.Value}

theorem invoked {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops) :
    VM.Trace e (VM.start (invoke m .reserve v xs limit) h) (VM.start (.done out) t) ↔
      ∃ work, ArrayConcat.Executes ops h v xs (out,t) work ∧ work ≤ limit :=
  (Implements.trace (invoke_iff ok v xs limit)).trans ArrayConcat.invoke_iff

theorem requested {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops) :
    VM.Trace e (VM.start (invoke m .stream v xs limit) h) (VM.start (.done out) t) ↔
      ArrayConcat.Checked ops h v xs limit (out,t) :=
  (Implements.trace (request_iff ok v xs limit)).trans ArrayConcat.request_iff

theorem same_result (ok : Models sys m ops) {value} :
    Runs sys (invoke m .stream v xs limit) h (.normal value) t ↔
      Runs sys (invoke m .reserve v xs limit) h (.normal value) t :=
  (request_iff ok v xs limit).trans (ArrayConcat.normal_request_iff.trans
    (invoke_iff ok v xs limit).symm)

theorem committed (ok : Models sys m ops) {mode}
    (ran : Runs sys (walk m mode target limit n xs) h out t)
    (start : n ≤ limit) (abrupt : ArrayConcat.Abrupt (out,t)) :
    ∃ before s j, ArrayConcat.All ops target h n before s j ∧
      ((xs = before ∧ Runs sys (finish m target j) s out t) ∨
        ∃ v after work, xs = before ++ v :: after ∧
          ArrayConcat.Interrupted ops target s j v (out,t) work ∧
          ∀ tail, Runs sys (walk m .reserve target work n (before ++ v :: tail)) h out t) := by
  have path : ∃ cost, ArrayConcat.Visits ops target h n xs (out,t) cost := by
    cases mode with
    | reserve =>
      obtain ⟨cost,p,_⟩ := (ArrayConcat.visit_iff start).mp ((reserved ok _ _ _ _).mp ran)
      exact ⟨cost,p⟩
    | stream => exact (ArrayConcat.stream_iff.mp ((streamed ok _ _ _ _).mp ran)).runs
  obtain ⟨cost,p⟩ := path
  obtain ⟨before,s,j,all,last⟩ := p.first_abrupt abrupt
  refine ⟨before,s,j,all,?_⟩
  rcases last with ⟨same,done,_⟩|⟨v,after,split,bad,closed⟩
  · exact .inl ⟨same,(finish_iff ok _ _).mpr done⟩
  refine .inr ⟨v,after,cost,split,bad,fun tail => (reserved ok _ _ _ _).mpr ?_⟩
  exact (ArrayConcat.visit_iff p.lower).mpr ⟨cost,closed tail,Nat.le_refl _⟩

end JsProof.Flow.ConcatSchedule

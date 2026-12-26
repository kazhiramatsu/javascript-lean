
import Test262AsyncCloseExec

/- Exact pre/post comparisons for every admitted descriptor and arbitrary
   initial counters and history. The two entries preceding a close record
   the iterable and iterator receivers. A getter or return method contributes
   precisely one more call. All three calls have an empty argument list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose

def entry (id base : Nat) : Entry := ⟨id,.object base,[]⟩

def beforeBody (m : Memory) : Memory :=
  { m with calls := m.calls ++ [entry 2 0] ++ [entry 3 1] }

def afterBody (m : Memory) : Memory :=
  { (beforeBody m) with iterations := m.iterations + 1 }

def after (prop : Property) (m : Memory) : Memory :=
  let t := afterBody m
  match prop with
  | .getter w _ =>
    { t with writes := if w then m.writes + 1 else m.writes, calls := t.calls ++ [entry 5 1] }
  | .method w _ =>
    { t with writes := if w then m.writes + 1 else m.writes, calls := t.calls ++ [entry 6 1] }
  | _ => t

def expectedStep (prior : Exit) : Property → Step
  | .absent | .null | .undef => .done prior
  | .symbol | .flag => .done (prefer prior .typeError)
  | .getter _ e | .method _ (.throws e) => .done (prefer prior (.throwValue e.value))
  | .method _ .object => .awaitResult prior (.object 11)
  | .method _ .primitive => .awaitResult prior (.primitive (.flag true))
  | .method _ (.rejects _) | .method _ .pending => .awaitResult prior (.object 12)

-- A specification independent of the object lookup and queue implementation.
def expected (body : Body) (property : Property) : Option Exit :=
  match property,body with
  | .method _ .pending, _ => none
  | _, .raise _ => some (.throwValue (.object 9))
  | .getter _ e, .stop | .method _ (.throws e), .stop | .method _ (.rejects e), .stop =>
    some (.throwValue e.value)
  | .symbol, .stop | .flag, .stop | .method _ .primitive, .stop => some .typeError
  | _, .stop => some (.normal ())

theorem before_body (p : Program) (m : Memory) :
    firstNext p m = some (initial p (beforeBody m)) := by
  obtain ⟨saved,counter,prop,body,obs,n,k⟩ := p
  cases prop <;> rfl

theorem body_step (p : Program) (m : Memory) :
    bodyRun p m = some (expectedStep p.body.exit p.property,initial p (after p.property m)) := by
  obtain ⟨saved,counter,prop,body,obs,n,k⟩ := p
  cases prop with
  | method w r => cases r <;> rfl
  | _ => rfl

theorem next_result (p : Program) (m : Memory) :
    afterNext p (initial p (beforeBody m)) =
      some (expectedStep p.body.exit p.property,initial p (after p.property m)) := by
  have h := body_step p m
  rw [bodyRun,before_body] at h
  exact h

theorem completion (p : Program) :
    conclusion p (expectedStep p.body.exit p.property) = some (expected p.body p.property) := by
  obtain ⟨saved,counter,prop,body,obs,n,k⟩ := p
  cases prop with
  | method w r => cases r <;> cases body <;> rfl
  | _ => cases body <;> rfl

theorem exact_effects (p : Program) (m : Memory) :
    ∃ op h, bodyRun p m = some (op,h) ∧ h.nodes = (initial p m).nodes ∧
      h.extra = after p.property m ∧ h.extra.iterations = m.iterations + 1 ∧
      h.extra.writes = m.writes + (if p.property.writes then 1 else 0) ∧
      conclusion p op = some (expected p.body p.property) := by
  rw [body_step]
  refine ⟨_,_,rfl,rfl,rfl,?_,?_,completion p⟩
  · change (after p.property m).iterations = _
    cases p.property <;> rfl
  · change (after p.property m).writes = _
    cases p.property with
    | getter w _ | method w _ => cases w <;> rfl
    | _ => rfl

theorem state_independent_of_body (p : Program) (m : Memory) (b : Body) :
    (bodyRun { p with body := b } m).map (fun pair => pair.2.extra) =
      (bodyRun p m).map (fun pair => pair.2.extra) := by
  rw [body_step,body_step]
  rfl

theorem pending_waits (b : Body) (write : Bool) :
    expected b (.method write .pending) = none := rfl

theorem thrown_wins (msg : Values.Text) (prop : Property) :
    expected (.raise msg) prop = none ∨
    expected (.raise msg) prop = some (.throwValue (.object 9)) := by
  cases prop with
  | method w r => cases r <;> first | exact .inl rfl | exact .inr rfl
  | _ => exact .inr rfl

theorem getter_effect (m : Memory) (e : Reason) :
    (after (.getter true e) m).calls = (beforeBody m).calls ++ [entry 5 1] ∧
    (after (.getter true e) m).writes = m.writes + 1 := ⟨rfl,rfl⟩

theorem method_effect (m : Memory) (r : Return) :
    (after (.method true r) m).calls = (beforeBody m).calls ++ [entry 6 1] ∧
    (after (.method true r) m).writes = m.writes + 1 := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncClose

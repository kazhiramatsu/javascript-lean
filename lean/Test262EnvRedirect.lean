import Test262AssignmentEnvCounterMessage

/-!
A counterfactual diagnostic for a compound assignment or an update. The
standard and hypothetical executions share the same reference, effects,
computed value and pre-write heap. Only the latter resolves a second time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnvRedirect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (State World)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open AssignmentEnvCounter (First first first_iff)

abbrev Tokens := AssignmentEnv.Tokens

structure Plan where
  context : Context State
  scope : List Record
  step : Option (Record × V × World)
  Ready : Record → V → World → Prop
  ready_iff : ∀ {r v t}, step = some (r,v,t) ↔ Ready r v t
  read : World → Option V
  expected : V

def Saved (p : Plan) (h : World) : Prop :=
  ∃ owner v t seen, p.Ready owner v t ∧
    Objects.Compound.Env.write p.context t owner v = some (.normal (),h) ∧
    p.read h = some seen ∧ ObjectBox.strict seen p.expected = true

def again (p : Plan) : Option World := do
  let (owner,v,t) ← p.step
  let (.normal (some later),other) ← Objects.Compound.Env.resolve p.context t p.scope | none
  guard (decide (owner ≠ later))
  let (.normal (),u) ← Objects.Compound.Env.write p.context other later v | none
  return u

def Redirected (p : Plan) (u : World) : Prop :=
  ∃ owner v t later other, p.Ready owner v t ∧
    Resolves p.context t p.scope (.normal (some later),other) ∧ owner ≠ later ∧
    Objects.Compound.Env.write p.context other later v = some (.normal (),u)

variable {p : Plan} {h u : World}

theorem again_iff : again p = some u ↔ Redirected p u := by
  unfold again
  constructor
  · intro ok
    obtain ⟨⟨owner,v,t⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨result,other⟩,second,ok⟩ := unpack ok
    cases result with
    | typeError | throwValue => cases ok
    | normal maybe =>
      cases maybe with
      | none => cases ok
      | some later =>
        obtain ⟨_,different,ok⟩ := unpack ok
        obtain ⟨⟨status,_⟩,put,done⟩ := unpack ok
        cases status <;> cases done
        exact ⟨owner,v,t,later,other,p.ready_iff.mp first,resolve_iff.mp second,
          of_decide_eq_true (guarded different),put⟩
  · rintro ⟨owner,v,t,later,other,first,second,distinct,put⟩
    have check : (guard (decide (owner ≠ later)) : Option Unit) = some () := by
      rw [decide_eq_true distinct];rfl
    exact repack (p.ready_iff.mpr first) (repack (resolve_iff.mpr second)
      (repack check (repack put rfl)))

def Fork (p : Plan) (h u : World) : Prop :=
  ∃ owner v t later other, p.Ready owner v t ∧
    Objects.Compound.Env.write p.context t owner v = some (.normal (),h) ∧
    Resolves p.context t p.scope (.normal (some later),other) ∧ owner ≠ later ∧
    Objects.Compound.Env.write p.context other later v = some (.normal (),u)

theorem same_result (normal : Saved p h) (alt : Redirected p u) : Fork p h u := by
  obtain ⟨owner,v,t,_,before,put,_⟩ := normal
  obtain ⟨_,_,_,later,other,one,two,ne,write⟩ := alt
  cases Option.some.inj ((p.ready_iff.mpr before).symm.trans (p.ready_iff.mpr one))
  exact ⟨owner,v,t,later,other,before,put,two,ne,write⟩

def predict (ts : Tokens) (p : Plan) : Option (V × V) := do
  let h ← again p
  let actual ← p.read h
  guard (!ObjectBox.strict actual p.expected)
  let lead ← first ts
  let diagnostic ← ObjectBox.plus (.primitive (.text lead)) actual
  return (actual,diagnostic)

def FirstFailure (ts : Tokens) (p : Plan) (actual diagnostic : V) (h : World) : Prop :=
  Redirected p h ∧ p.read h = some actual ∧
  ObjectBox.strict actual p.expected = false ∧
  ∃ lead, First lead ts ∧ ObjectBox.plus (.primitive (.text lead)) actual = some diagnostic

variable {ts : Tokens} {actual diagnostic : V}

theorem predict_iff : predict ts p = some (actual,diagnostic) ↔
    ∃ h, FirstFailure ts p actual diagnostic h := by
  unfold predict
  constructor
  · intro ok
    obtain ⟨h,run,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,failed,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,msg,done⟩ := unpack ok
    cases done
    have ne : ObjectBox.strict actual p.expected = false := by
      have no := guarded failed
      cases hit : ObjectBox.strict actual p.expected with
      | false => rfl
      | true => rw [hit] at no;cases no
    exact ⟨h,again_iff.mp run,read,ne,_,first_iff.mp found,msg⟩
  · rintro ⟨_,run,read,failed,_,found,msg⟩
    refine repack (again_iff.mpr run) (repack read ?_)
    rw [failed]
    exact repack (x := ()) rfl (repack (first_iff.mpr found) (repack msg rfl))

theorem differs (normal : Saved p h) (bad : FirstFailure ts p actual diagnostic u) : h ≠ u := by
  intro eq
  cases eq
  obtain ⟨_,_,_,_,_,_,read,same⟩ := normal
  obtain ⟨_,seen,failed,_⟩ := bad
  cases Option.some.inj (read.symm.trans seen)
  cases same.symm.trans failed

def check (ts : Tokens) (q : Option Plan) (actual : V) (message : String) : Bool :=
  (bytes message).all (fun c => c.toNat ≤ 127) &&
    decide (q.bind (predict ts) = some (actual,str message))

def Contrast (ts : Tokens) (q : Option Plan) (h : World) (actual : V) (message : String) : Prop :=
  (bytes message).all (fun c => c.toNat ≤ 127) = true ∧
  ∃ p u, q = some p ∧ Saved p h ∧ FirstFailure ts p actual (str message) u ∧
    Fork p h u ∧ h ≠ u

theorem contrast {q : Option Plan} {message : String}
    (standard : ∀ {p}, q = some p → Saved p h)
    (checked : check ts q actual message = true) : Contrast ts q h actual message := by
  rw [check,Bool.and_eq_true] at checked
  obtain ⟨p,projected,result⟩ := unpack (of_decide_eq_true checked.2)
  obtain ⟨u,bad⟩ := predict_iff.mp result
  have normal := standard projected
  exact ⟨checked.1,p,u,projected,normal,bad,same_result normal bad.1,differs normal bad⟩
end JsProof.Test262.EnvRedirect

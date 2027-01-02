import JModelAssignProxyOrder

/-! Resolve the source binding before choosing a fresh or named
destination. Do not permit a missing receiver or an unrelated
source name to be treated as a caught assignment error. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}
open Test262.ProxyAssignments (Call Use step)
variable {a : Call} {use : Use}

def prepare (a : Call) : Code (Binding × ObjectId) :=
  .read fun h => fetch h.extra.binding fun b =>
    insist (decide (b.sourceName = a.sourceName)) <|
      if a.freshTarget then
        let (id,ready) := h.allocate {}
        .write ready (.done (b,id))
      else fetch h.extra.receiver fun id => .done (b,id)

def pack (p : Binding × ObjectId × Realm) := ((p.1,p.2.1),p.2.2)

theorem prepared (a h) : effect (prepare a) h = (Call.prepare h a).map pack := by
  rw [prepare,effect,Call.prepare]
  cases h.extra.binding with
  | none => rfl
  | some b =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some,guard]
    by_cases name : b.sourceName = a.sourceName
    · rw [decide_eq_true name,ite_eq_left name]
      cases a.freshTarget <;> cases h.extra.receiver <;> rfl
    · rw [decide_eq_false name,ite_eq_right name]; rfl

theorem prepared_iff : Runs machine (prepare a) h (b,i) t ↔
    a.prepare h = some (b,i,t) := by
  rw [runs_iff,prepared]
  cases a.prepare h with
  | none => constructor <;> intro eq <;> cases eq
  | some p =>
    obtain ⟨_,_,_⟩ := p
    constructor <;> intro eq <;> cases eq <;> rfl

def store (h : Realm) (id : ObjectId) :=
  {h with extra := {h.extra with result := some (some id)}}

def receive (use : Use) : TransferVM.Continuation Store :=
  fun reply => .read fun h =>
    if h.extra.invalid then .blocked "invalid trap" else
      match use,reply with
      | .expect true,.typeError => .done ()
      | .expect false,.throwValue (.object id) =>
        insist (h.extra.errors.contains id) (.done ())
      | .ignore,.normal _ => .done ()
      | .store,.normal (.object id) =>
        insist h.extra.result.isSome
          (.write (store h id) (.done ()))
      | _,_ => .blocked "unexpected result"

theorem followed (use) : TransferVM.Following (receive use) (fun tr => Use.consume tr use) := by
  rintro ⟨reply,h,events⟩
  dsimp only [receive,effect,Use.consume]
  cases h.extra.invalid with
  | true => rfl
  | false =>
    cases use with
    | expect kind =>
      cases kind with
      | true => cases reply <;> rfl
      | false =>
        cases reply with
        | throwValue v =>
          cases v with
          | object id =>
            dsimp only [ite_false,Bool.false_eq_true]
            cases h.extra.errors.contains id <;> rfl
          | _ => rfl
        | _ => rfl
    | ignore => cases reply <;> rfl
    | store =>
      cases reply with
      | normal v =>
        cases v with
        | object id =>
          dsimp only [ite_false,Bool.false_eq_true]
          cases h.extra.result.isSome <;> rfl
        | _ => rfl
      | _ => rfl

def invoke (a : Call) (use : Use) : Code Unit :=
  (prepare a).bind fun (b,i) =>
    TransferVM.deliver (port b) (.object i) [.object b.proxy] (receive use)

theorem invoke_effect (cmp a use h) :
    effect (invoke a use) h = (step cmp h (.invoke a use)).map receipt := by
  rw [invoke,sequence,prepared,step]
  cases Call.prepare h a with
  | none => rfl
  | some args =>
    obtain ⟨b,i,t⟩ := args
    exact TransferVM.deliver_effect (handles b) (followed use)

theorem invoked_iff :
    Runs machine (invoke a use) h () t ↔
      ∃ b i ready out, Runs machine (prepare a) h (b,i) ready ∧
        TransferVM.History (port b) (methods b) ready (.object i) [.object b.proxy] out ∧
        Snapshot b ready i out ∧ use.consume out = some t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨⟨b,i⟩,ready,prep,run⟩
    obtain ⟨out,seen,used⟩ := (TransferVM.observed (handles b) (followed use)).mp run
    exact ⟨_,_,_,_,prep,seen,snapshot seen,used⟩
  · rintro ⟨b,i,ready,out,prep,seen,_,used⟩
    exact ⟨_,_,prep,(TransferVM.observed (handles b) (followed use)).mpr ⟨_,seen,used⟩⟩

end JsProof.JSCert.Registered.ProxyCopy

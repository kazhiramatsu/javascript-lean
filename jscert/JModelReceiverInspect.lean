import JModelReceiverGlobal
import FlowSeries

/-!
Keep the receiver supplied to Get. Looking up a property on an
unboxed primitive can allocate a new object. Pass that exact store
to the typeof observation and to every later assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Forwarded
open Test262 Test262.ForwardReceiver
open DescriptorScripts (Store V bindName normalObject)
open Objects.Assign (bind_some_iff)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : DescriptorScripts.Store} {p : ForwardReceiver.Program}
  {v x : V} {target : ForwardReceiver.Target} {strict dynamic real : Bool}
  {src input name : String} {q : ForwardReceiver.Observation}

variable {b : Base} {key : Option String} {qs : List ForwardReceiver.Observation}

def inspect (b : Base) (key : Option String) : Code DescriptorScripts.Store V :=
  .read fun h => fetch (base h b) fun self =>
    match key with
    | none => .done self
    | some name =>
      fetch (lookupBase h self) fun (i,u) => .write u <|
        get i (.string (Assignments.ascii name)) self

theorem inspected : Runs machine (inspect b key) s v t ↔
    observe s b key = some (v,t) := by
  rw [inspect,Runs.read_iff,fetching]
  cases key with
  | none =>
    constructor
    · rintro ⟨_,get,done⟩
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
      exact bind_some_iff.mpr ⟨_,get,rfl⟩
    · intro ok
      obtain ⟨_,get,done⟩ := bind_some_iff.mp ok
      cases done
      exact ⟨_,get,.done⟩
  | some name =>
    constructor
    · rintro ⟨_,get,more⟩
      obtain ⟨⟨i,u⟩,lookup,run⟩ := fetching.mp more
      have hit := Objects.get_iff.mp (read_iff.mp (Runs.write_iff.mp run))
      exact bind_some_iff.mpr ⟨_,get,bind_some_iff.mpr ⟨_,lookup,
        bind_some_iff.mpr ⟨_,hit,rfl⟩⟩⟩
    · intro ok
      obtain ⟨self,i,u,get,lookup,hit⟩ := receiver_preserved ok
      exact ⟨self,get,fetching.mpr ⟨_,lookup,.write (read_iff.mpr hit)⟩⟩

def checkOne (q : ForwardReceiver.Observation) : Code DescriptorScripts.Store Unit :=
  (inspect q.base q.key).bind fun v => .read fun h =>
    require (display q h v = .primitive q.expected) (.done ())

theorem checked : Runs machine (checkOne q) s () t ↔
    ∃ v, observe s q.base q.key = some (v,t) ∧ display q t v = .primitive q.expected := by
  rw [checkOne,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,hit,rest⟩
    obtain ⟨eq,done⟩ := require_iff.mp (Runs.read_iff.mp rest)
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
    exact ⟨v,inspected.mp hit,eq⟩
  · rintro ⟨v,hit,eq⟩
    exact ⟨v,t,inspected.mpr hit,.read (require_iff.mpr ⟨eq,.done⟩)⟩

theorem observed : Runs machine (Flow.Series.compile checkOne qs) s () t ↔
    ForwardReceiver.Observed s qs t := by
  constructor
  · intro ok
    induction qs generalizing s with
    | nil => cases Flow.Series.empty.mp ok; exact .done
    | cons q qs ih =>
      obtain ⟨u,one,more⟩ := Flow.Series.cons.mp ok
      obtain ⟨_,hit,eq⟩ := checked.mp one
      exact .next hit eq (ih more)
  · intro ok
    induction ok with
    | done => exact .done
    | next hit eq _ ih => exact Flow.Series.cons.mpr ⟨_,checked.mpr ⟨_,hit,eq⟩,ih⟩

end JsProof.JSCert.Registered.Forwarded

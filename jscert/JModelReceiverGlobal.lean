import JModelReceiverCall

/-!
Unresolvable sloppy assignment must write the Script global, read it
back and compare the value. Keep the target and receiver as separate
arguments so a later primitive lookup can use a temporary wrapper.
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

variable {i : Objects.ObjectId} {k : Objects.Key}

def get (i : Objects.ObjectId) (k : Objects.Key) (self : V) : Code DescriptorScripts.Store V :=
  .read fun h => fetch (Objects.get BoundInvocation.deny h i k self h.nodes.length)
    fun (result,t) => match result with
    | .normal v => .write t (.done v)
    | _ => .blocked "Expected normal property access."

theorem read_iff : Runs machine (get i k x) s v t ↔
    Objects.Get BoundInvocation.deny s i k x s.nodes.length (.normal v,t) := by
  rw [get,Runs.read_iff,fetching,Objects.get_iff]
  constructor
  · rintro ⟨⟨c,_⟩,hit,done⟩
    cases c with
    | normal =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact hit
    | _ => cases done
  · exact fun hit => ⟨_,hit,.write .done⟩

def writeGlobal (strict : Bool) (name : String) (v : V) : Code DescriptorScripts.Store Unit :=
  let k := Objects.Key.string (Assignments.ascii name)
  require (strict = false) <|
  (put global k v).bind fun _ => (get global k (.object global)).bind fun y =>
    require (y = v) (.done ())

theorem written : Runs machine (writeGlobal strict name v) s () t ↔
    globalWrite strict s name v = some t := by
  unfold writeGlobal
  rw [require_iff]
  constructor
  · rintro ⟨rfl,run⟩
    obtain ⟨⟨⟩,u,set,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨y,_,read,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨eq,fin⟩ := require_iff.mp done
    subst y
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp fin
    have change := Objects.set_iff.mp (assigned.mp set)
    have hit := Objects.get_iff.mp (read_iff.mp read)
    exact DescriptorScripts.guard_then.mpr ⟨rfl,bind_some_iff.mpr ⟨_,change,bind_some_iff.mpr
      ⟨_,hit,DescriptorScripts.guard_then.mpr ⟨(Test262.Properties.same_iff _ _).mpr rfl,rfl⟩⟩⟩⟩
  · intro ok
    obtain ⟨sloppy,u,set,hit⟩ := recorded ok
    exact ⟨sloppy,Runs.bind_iff.mpr ⟨(),u,assigned.mpr set,Runs.bind_iff.mpr
      ⟨v,t,read_iff.mpr hit,require_iff.mpr ⟨rfl,.done⟩⟩⟩⟩

def install (strict : Bool) : Origin → Code DescriptorScripts.Store Unit
  | .implicitGlobal x => writeGlobal strict x (.object callee)
  | _ => .done ()

def prepare (real strict : Bool) (p : ForwardReceiver.Program) : Code DescriptorScripts.Store Unit :=
  (setup real p).bind fun _ => install strict p.invoke.target.origin

theorem prepared : Runs machine (prepare false strict p) realm () t ↔
    ForwardReceiver.prepare strict p = some t := by
  rw [prepare,Runs.bind_iff,ForwardReceiver.prepare]
  constructor
  · rintro ⟨⟨⟩,u,init,rest⟩
    refine bind_some_iff.mpr ⟨u,setup_iff.mp init,?_⟩
    cases org : p.invoke.target.origin <;> rw [org] at rest
    case implicitGlobal => exact written.mp rest
    all_goals exact congrArg some (Runs.done_iff.mp rest).2
  · intro ok
    obtain ⟨u,init,rest⟩ := bind_some_iff.mp ok
    refine ⟨(),u,setup_iff.mpr init,?_⟩
    cases org : p.invoke.target.origin <;> rw [org] at rest
    case implicitGlobal => exact written.mpr rest
    all_goals cases rest; exact .done

end JsProof.JSCert.Registered.Forwarded

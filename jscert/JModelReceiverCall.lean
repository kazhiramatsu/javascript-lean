import JModelReceiverSetup

/-!
Both call and apply have no positional arguments in this grammar.
Bind this using the target's own strictness, keep any allocated box,
write the property through the resulting object and return as directed.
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

def put (i : Objects.ObjectId) (k : Objects.Key) (v : V) : Code DescriptorScripts.Store Unit :=
  .read fun h => fetch (BoundInvocation.put h i k v) fun t => .write t (.done ())

theorem assigned : Runs machine (put i k v) s () t ↔
    Objects.Set BoundInvocation.deny s i k v (.object i) s.nodes.length (.normal true,t) := by
  rw [put,Runs.read_iff,fetching,Objects.set_iff]
  constructor
  · rintro ⟨_,hit,done⟩
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
    obtain ⟨⟨c,h⟩,set,rest⟩ := bind_some_iff.mp hit
    cases c with
    | normal flag => cases flag <;> cases rest; exact set
    | _ => cases rest
  · intro set
    exact ⟨t,by rw [BoundInvocation.put,set];rfl,.write .done⟩

def bindReceiver (strict : Bool) (target : ForwardReceiver.Target) (x : V) :
    Code DescriptorScripts.Store Objects.ObjectId :=
  .read fun h => fetch (Objects.ArrayCallback.bindThis box global (target.strict strict) h x)
    fun (self,t) => match self with
    | .object i => .write t (.done i)
    | _ => .blocked "The receiver for the assignment must be an object."

theorem bound : Runs machine (bindReceiver strict target x) s i t ↔
    Objects.ArrayCallback.BindsThis box global s (target.strict strict) x (.object i) t := by
  rw [bindReceiver,Runs.read_iff,fetching,← Objects.ArrayCallback.bindThis_iff]
  constructor
  · rintro ⟨⟨self,u⟩,hit,done⟩
    cases self with
    | object j =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact hit
    | _ => cases done
  · exact fun hit => ⟨_,hit,.write .done⟩

def invoke (strict : Bool) (b : ForwardReceiver.Target) (x : V) : Code DescriptorScripts.Store V :=
  (bindReceiver strict b x).bind fun i =>
    (put i (.string (Assignments.ascii b.key)) (.primitive b.value)).bind fun _ =>
      .done (if b.returnsThis then .object i else .undef)

theorem returned : Runs machine (invoke strict target x) s v t ↔
    ForwardReceiver.Returned strict target s x v t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨i,u,self,rest⟩
    obtain ⟨⟨⟩,_,write,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨i,u,bound.mp self,assigned.mp write,rfl⟩
  · rintro ⟨i,u,self,write,rfl⟩
    exact ⟨i,u,bound.mpr self,Runs.bind_iff.mpr ⟨(),t,assigned.mpr write,.done⟩⟩

theorem dispatch (method : ForwardReceiver.Method) :
    Runs machine (invoke strict target x) s v t ↔
    ForwardReceiver.dispatch strict target s x method = some (.normal v,t) :=
  returned.trans dispatch_iff.symm

theorem compiled_box (compiled : target.origin = .compiled) (self : target.returnsThis = true)
    (eligible : Objects.ArrayCallback.boxable x = true) (ok : Runs machine (invoke strict target x) s v t) :
    ∃ i, v = .object i ∧ s.node i = none := by
  have sloppy : target.strict strict = false := by
    rw [Target.strict,compiled]
    cases strict <;> rfl
  exact primitive_returned sloppy self eligible (returned.mp ok)

end JsProof.JSCert.Registered.Forwarded

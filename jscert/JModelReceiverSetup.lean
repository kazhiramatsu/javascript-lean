import Test262ForwardReceiver
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Install a subject, then allocate the surrounding constructor result.
The pinned evaluator returns early for a nonempty subject. Make this
choice explicit and exhibit a heap where the two behaviors differ.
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

def subject : Option (String × Seed) → Code DescriptorScripts.Store Unit
  | none => .done ()
  | some (name,seed) =>
    .read fun h => fetch (make h seed) fun (v,t) => .write (bindName t name v) (.done ())

def surround : Surround → Code DescriptorScripts.Store Unit
  | .construct _ out => .read fun h =>
    let (i,t) := h.allocate normalObject
    .write (bindName t out (.object i)) (.done ())
  | _ => .done ()

def context (real : Bool) (p : ForwardReceiver.Program) :=
  if real || p.subject.isNone then surround p.invoke.context else .done ()

def setup (real : Bool) (p : ForwardReceiver.Program) : Code DescriptorScripts.Store Unit :=
  (subject p.subject).bind fun _ => context real p

theorem setup_iff : Runs machine (setup false p) realm () t ↔
    ForwardReceiver.setup p = some t := by
  obtain ⟨seed,op,qs⟩ := p
  cases seed with
  | none =>
    obtain ⟨method,target,arg,ctx,res⟩ := op
    cases ctx <;> exact Flow.Linear.store_iff
  | some pair =>
    obtain ⟨name,seed⟩ := pair
    rw [setup,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,u,first,last⟩
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp last
      obtain ⟨⟨v,h⟩,make,done⟩ := fetching.mp (Runs.read_iff.mp first)
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact bind_some_iff.mpr ⟨_,make,rfl⟩
    · intro ok
      obtain ⟨⟨v,h⟩,make,done⟩ := bind_some_iff.mp ok
      cases done
      exact ⟨(),_,.read (fetching.mpr ⟨_,make,.write .done⟩),.done⟩

def independent (p : ForwardReceiver.Program) :=
  match p.invoke.context with
  | .construct .. => p.subject.isNone
  | _ => true

theorem compatible (ind : independent p = true) :
    setup true p = setup false p := by
  obtain ⟨seed,⟨op,b,x,ctx,res⟩,qs⟩ := p
  cases ctx <;> cases seed <;> first | rfl | cases ind

theorem allocates {ctor : String} (ctx : p.invoke.context = .construct ctor name)
    (prefixRun : Runs machine (subject p.subject) s () u) :
    let (i,h) := u.allocate normalObject
    Runs machine (setup true p) s () (bindName h name (.object i)) := by
  change Runs machine (setup true p) s () (bindName (u.allocate normalObject).2 name (.object (u.allocate normalObject).1))
  rw [setup,Runs.bind_iff]
  refine ⟨(),u,prefixRun,?_⟩
  rw [context,ctx]
  exact .read (.write .done)

def overlap : ForwardReceiver.Program :=
  ⟨some ("obj",.literal .undef),
    ⟨.call,⟨.literal,"x",.flag true,false⟩,.direct .null,.construct "Factory" "out",none⟩,[]⟩

theorem overlap_witness :
    ∃ old actual, ForwardReceiver.setup overlap = some old ∧
      Runs machine (setup true overlap) realm () actual ∧
      DescriptorScripts.lookup old "out" = none ∧
      DescriptorScripts.lookup actual "out" = some (.object 3) ∧ old ≠ actual := by
  let old := bindName realm "obj" (Objects.Value.primitive .undef)
  let actual := bindName (old.allocate normalObject).2 "out" (.object 3)
  refine ⟨old,actual,rfl,?_,rfl,rfl,?_⟩
  · exact Runs.bind_iff.mpr ⟨(),old,.read (.write .done),.read (.write .done)⟩
  · intro eq
    have impossible : (3 : Nat) = 4 := congrArg (fun h : Store => h.nodes.length) eq
    cases impossible

end JsProof.JSCert.Registered.Forwarded

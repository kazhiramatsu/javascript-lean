import JModelModuleGoalRead
import JModelModuleIntrinsicHeap
import Test262DynamicErrored
import FlowModuleEffects

/-!
The dependency is lexed as a Module with the no-line-terminator
constraint after throw. Match its concrete error allocation to the
linked module's evaluation result. Keep scanner fuel existential
because Throws is specified by Scanned rather than a fixed lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.FailureRead
open Test262 Test262.DynamicErrored
open Flow (Runs System)
open Flow.Linear (machine)
open Values (Text)
open Modules (File)
variable {W Q R : Type} {sys : System W Q R} {s : W} {f : DynamicErrored.Failure}
  {strict : Bool} {root dep : File} {p : DynamicErrored.Program} {message : Text}

theorem caller_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicErrored.parse root.source) s p s ↔
      Caller strict root.source p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both _ strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.read

def throwingBody : Runtime.Tokens → Option Text
  | [⟨.word "throw",_⟩,⟨.word "new",false⟩,⟨.word "Error",_⟩,
      ⟨.lp,_⟩,⟨.str text,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some text
  | _ => none

theorem throwing_eq (ts : Runtime.Tokens) : throwingBody ts = throwing ts := rfl

theorem throw_iff :
    ModuleRead.Read sys throwing dep s message s ↔ Throws dep.source message := by
  rw [ModuleRead.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨ts,lexed,body⟩
    rw [← throwing_eq] at body
    unfold throwingBody at body
    split at body
    · cases body; exact ⟨_,_,_,_,_,_,lexed⟩
    · cases body
  · rintro ⟨a,b,c,d,e,f,lexed⟩
    exact ⟨_,lexed,rfl⟩

def construct (msg : Text) : IntrinsicHeap.Code Nat :=
  (IntrinsicHeap.load 9 "prototype").bind fun proto =>
    IntrinsicHeap.allocate (DynamicErrored.error proto msg)

theorem constructed (msg : Text) (b : DynamicActive.Batch) :
    Runs machine (construct msg) (initial,b) (cause msg).reason ((cause msg).heap,b) :=
  Flow.Runs.bind_iff.mpr ⟨10,(initial,b),
    IntrinsicHeap.load_iff.mpr ⟨(created msg).prototype,rfl⟩,IntrinsicHeap.allocate_iff.mpr ⟨rfl,rfl⟩⟩

theorem construct_iff (b : DynamicActive.Batch) :
    Runs machine (construct message) (initial,b) f.reason (f.heap,b) ↔ f = cause message := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff.mp (constructed message b)]
  cases f
  exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

def Site (sys : System W Q R) (s : W) (strict : Bool) (root dep : File)
    (p : DynamicErrored.Program) (msg : Text) (f : DynamicErrored.Failure) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicErrored.parse root.source) s p s ∧
    Modules.Parse.ascii p.path = some dep.name ∧
    (DynamicArgument.host root.name dep).valid dep.name = true ∧
    ModuleRead.Read sys throwing dep s msg s ∧
    ModuleEffectsComposition.Evaluated model [⟨dep.name,msg⟩] dep.name (some f) ∧
    Runs machine (construct msg) (initial,{}) f.reason (f.heap,{})

theorem site_iff : Site sys s strict root dep p message f ↔
    Caller strict root.source p ∧ Modules.Parse.ascii p.path = some dep.name ∧
    (DynamicArgument.host root.name dep).valid dep.name = true ∧ Throws dep.source message ∧
    ModuleEffects.Evaluated model [⟨dep.name,message⟩] dep.name (some f) ∧
    f = cause message ∧ Created message f := by
  rw [Site,caller_iff,throw_iff,ModuleEffectsComposition.evaluated_iff,construct_iff]
  constructor
  · rintro ⟨a,b,c,d,e,rfl⟩; exact ⟨a,b,c,d,e,rfl,created message⟩
  · rintro ⟨a,b,c,d,e,g,_⟩; exact ⟨a,b,c,d,e,g⟩

end JsProof.JSCert.Registered.FailureRead

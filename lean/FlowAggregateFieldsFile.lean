import FlowAggregateFieldsRun

/-!
Prototype checks use the complete built-in prototype projection, while
instance scripts use the constructor heap. In the latter, every assertion
runs on the same continuing store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateFieldsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff)
open ErrorIdentity (seed Ready)
open ErrorCauseComposition (define define_iff probe probe_iff slot slot_iff)
open ErrorCause (Changed hidden errorsKey)
open AggregateFields (V Message Store Test Copied Expected Field ctor empty)
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii)
variable {h t : Store} {i j : ObjectId} {m : Message} {x : Test}
  {xs ys : List Test} {e : Expected} {k : Field}

open AggregateFields (realm lex parse approved)
variable {p : AggregateFields.Program} {helper : Bool}

def Reads :=
  Trace (read noGetters ctor ErrorIdentity.prototypeKey 1) realm (.object AggregateFields.p) realm

theorem reads_iff : Reads ↔ AggregateFields.reads := read_iff

def Inspected (k : Field) (e : Expected) :=
  Reads ∧ e.flags.matches ∧
    ∃ t, Trace (probe AggregateFields.p k.key (text e.value)) realm () t

theorem inspect_iff : Inspected k e ↔ AggregateFields.inspect k e := by
  refine and_congr reads_iff (and_congr Iff.rfl (exists_congr fun _ => ?_))
  exact ⟨fun path => ⟨probe_iff.mp path,frame path⟩,fun seen => probe_iff.mpr seen.1⟩

def Observed (helper : Bool) (p : AggregateFields.Program) :=
  p.helper = helper ∧
  match p with
  | .cases _ xs => ∃ t, Trace (run xs) seed () t
  | .absentErrors => Reads ∧ Trace (slot AggregateFields.p errorsKey none) realm () realm
  | .builtin k e => Inspected k e

theorem observed_iff : Observed helper p ↔ AggregateFields.Observed helper p := by
  unfold Observed AggregateFields.Observed
  refine and_congr Iff.rfl ?_
  cases p with
  | cases =>
    refine exists_congr fun _ => ?_
    exact ⟨fun path => ⟨(run_iff ErrorIdentity.ready).mp path,preserves ErrorIdentity.ready path⟩,
      fun run => (run_iff ErrorIdentity.ready).mpr run.1⟩
  | absentErrors =>
    exact and_congr reads_iff (slot_iff.trans ⟨And.left,fun node => ⟨node,rfl⟩⟩)
  | builtin => exact inspect_iff

theorem approved_iff : approved helper p = true ↔ Observed helper p :=
  AggregateFields.approved_iff.trans observed_iff.symm

def Pass (helper : Bool) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed helper p

theorem pass_iff {strict src} : Pass helper strict src ↔ AggregateFields.Pass helper strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true :=
  AggregateFields.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.AggregateFieldsComposition

import JModelLegacyMetadata
import JModelPipeline

/-!
Both metadata and accessor scripts use the actual file's lexer and parser.
A continuation receives the parsed program in the resulting test realm.
Its execution starts after the final helper call or statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Test262 Test262.LegacyAccessors
open PropertyComposition (Invocation probe probe_iff final_heap)
open Flow (Plan Runs System)
open Flow.ObjectEffect (require require_iff)
variable {sys : System Store PropertyComposition.Invocation Unit} {h t : Store} {d : LegacyAccessors.Metadata}

variable {helper strict : Bool} {src body : String} {p : LegacyAccessors.Program}

def check (helper : Bool) : LegacyAccessors.Program → ActionCode Unit
  | .metadata d => (require helper).bind fun _ => trial d
  | .script cs => (require (relevant helper cs)).bind fun _ => execute (closed operations) cs

def Final (helper : Bool) (t : Store) : LegacyAccessors.Program → Prop
  | .metadata d => helper = true ∧ Trial d LegacyAccessors.initial t
  | .script cs => relevant helper cs = true ∧
    ∃ u, Prepared LegacyAccessors.initial cs u ∧ Ran u cs t

theorem checked_iff : Runs sys (check helper p) LegacyAccessors.initial () t ↔
    Final helper t p := by
  cases p with
  | metadata d =>
    rw [check,Final,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,head,tail⟩
      obtain ⟨enabled,rfl⟩ := require_iff.mp head
      exact ⟨enabled,trial_iff.mp tail⟩
    · rintro ⟨enabled,path⟩
      exact ⟨(),_,require_iff.mpr ⟨enabled,rfl⟩,trial_iff.mpr path⟩
  | script cs =>
    rw [check,Final,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,head,tail⟩
      obtain ⟨enabled,rfl⟩ := require_iff.mp head
      exact ⟨enabled,(executed matches_closed).mp tail⟩
    · rintro ⟨enabled,path⟩
      exact ⟨(),_,require_iff.mpr ⟨enabled,rfl⟩,(executed matches_closed).mpr path⟩

theorem passed :
    (∃ t, Runs sys (check helper p) LegacyAccessors.initial () t) ↔ p.Success helper := by
  rw [exists_congr (fun _ => checked_iff)]
  cases p with
  | metadata d =>
    constructor
    · rintro ⟨u,enabled,q,req,data,ne,ran⟩
      exact ⟨enabled,q,u,req,data,ne,ran⟩
    · rintro ⟨enabled,q,u,req,data,ne,ran⟩
      exact ⟨u,enabled,q,req,data,ne,ran⟩
  | script cs =>
    constructor
    · rintro ⟨u,enabled,run⟩
      exact ⟨enabled,u,run⟩
    · rintro ⟨enabled,u,run⟩
      exact ⟨u,enabled,run⟩

def resume (helper : Bool) (body : String) {A : Type}
    (k : LegacyAccessors.Program → ActionCode A) : ActionCode A :=
  (decode lexAll parse body).bind fun p => (check helper p).bind fun _ => k p

theorem resume_iff {A : Type} {a : A} {k : LegacyAccessors.Program → ActionCode A} :
    Runs sys (resume helper body k) LegacyAccessors.initial a t ↔
      ∃ ts p u, lexAll body = .ok ts ∧ parse ts = some p ∧
        Runs sys (check helper p) LegacyAccessors.initial () u ∧ Runs sys (k p) u a t := by
  rw [resume,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,read,run⟩
    obtain ⟨ts,lex,parsed,rfl⟩ := decode_iff.mp read
    obtain ⟨⟨⟩,u,done,tail⟩ := Runs.bind_iff.mp run
    exact ⟨ts,p,u,lex,parsed,done,tail⟩
  · rintro ⟨ts,p,u,lex,parsed,done,tail⟩
    exact ⟨p,_,decode_iff.mpr ⟨ts,lex,parsed,rfl⟩,Runs.bind_iff.mpr ⟨(),u,done,tail⟩⟩

def Source (helper strict : Bool) (src : String) :=
  ∃ head body p t, src = script strict (head ++ body) ∧ headerGrammar head = true ∧
    ∀ exp, Flow.VM.Trace exp (Flow.VM.start (resume helper body .done) LegacyAccessors.initial)
      (Flow.VM.start (.done p) t)

theorem file : LegacyAccessors.Pass helper strict src ↔ Source helper strict src := by
  constructor
  · rintro ⟨ts,p,⟨head,body,same,h,scan⟩,parsed,ok⟩
    obtain ⟨t,run⟩ := (passed (sys := Flow.plain (fun _ => .done ()))).mpr ok
    have final := checked_iff.mp run
    exact ⟨head,body,p,t,same,(headerOK_eq head).symm.trans h,fun _ =>
      Flow.VM.execution_iff.mpr (resume_iff.mpr ⟨ts,p,t,scan,parsed,checked_iff.mpr final,.done⟩)⟩
  · rintro ⟨head,body,p,t,same,h,path⟩
    have fresh := path (fun _ => .done ())
    obtain ⟨ts,_,_,scan,parsed,done,tail⟩ := resume_iff.mp
      (Flow.VM.execution_iff.mp fresh)
    cases tail
    exact ⟨ts,p,⟨head,body,same,(headerOK_eq head).trans h,scan⟩,parsed,passed.mp ⟨_,done⟩⟩

end JsProof.JSCert.Registered.Accessors

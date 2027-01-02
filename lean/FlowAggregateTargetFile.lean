import FlowAggregateTargetLoop
import FlowAggregateTargetDirect

/-!
The dynamic-code gate is preserved for the fallback script. Both custom
and fallback cases begin by allocating the shared newTarget. Each check
uses the resulting heap. A custom inherited property is read through
the selected parent after construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
open ErrorRender (text noGetters)
open ErrorIdentity (seed Ready Target prototypeKey)
open ErrorBrandComposition (place place_iff)
open ErrorRenderComposition (normal normal_iff)
open AggregateFields (Store Message V ctor empty)
open AggregateTarget (Sites start target sites input custom post newId choose)
open GlobalVisibility (varKey)
variable {h t : Store} {i j : ObjectId} {v : V} {x : Option Nat}
  {vs ws : List V} {n expected : Nat}

open AggregateTarget (lex parse approved first values number)
open Flow.PrototypeGraph (direct)
open ErrorRenderComposition (read read_iff)

def Custom (n expected : Nat) :=
  ∃ h i t, Trace (bootstrap (some n)) seed () h ∧
    Trace (construct (some n) (.object custom)) h i t ∧
    Trace (direct i) t (.normal (.object custom)) t ∧
    Trace (read noGetters i (varKey "x") 2) t (number expected) t

theorem custom_iff : Custom n expected ↔ AggregateTarget.Custom n expected := by
  constructor
  · rintro ⟨h,i,t,began,built,parent,found⟩
    cases (unique began (bootstrapped (some n))).2
    obtain ⟨rfl,rfl⟩ := (construct_iff (first (some n))).mp built
    exact ⟨AggregateTarget.construct (first (some n)) _,parent_iff.mp parent,read_iff.mp found⟩
  · rintro ⟨made,parent,found⟩
    exact ⟨_,_,_,bootstrapped _,constructed made,parent_iff.mpr parent,read_iff.mpr found⟩

def fallback (vs : List V) : Code Store Unit :=
  (bootstrap none).bind fun _ => loop vs

theorem fallback_iff : Trace (fallback vs) seed () t ↔
    AggregateTarget.Loop (start none) vs t ∧ AggregateTarget.World t none := by
  rw [fallback,then_iff]
  constructor
  · rintro ⟨h,began,path⟩
    cases (unique began (bootstrapped none)).2
    exact ⟨(loop_iff (first none)).mp path,(preserves (first none) path).1⟩
  · rintro ⟨ran,_⟩; exact ⟨_,bootstrapped _,(loop_iff (first none)).mpr ran⟩

variable {p : AggregateTarget.Program} {dynamic : Bool}

def Observed (dynamic : Bool) (p : AggregateTarget.Program) :=
  p.dynamic = dynamic ∧
  match p with
  | .call s => Objects.Strings.allowed s = true ∧ Direct seed none (.text s)
  | .standard => Direct seed (some ctor) .absent
  | .customValue n expected => Custom n expected
  | .fallback n s => ∃ t, Trace (fallback (values n s)) seed () t

theorem observed_iff : Observed dynamic p ↔ AggregateTarget.Observed dynamic p := by
  unfold Observed AggregateTarget.Observed
  refine and_congr Iff.rfl ?_
  cases p with
  | call s =>
    exact and_congr_right fun yes => direct_iff ErrorIdentity.ready (m := .text s) yes
  | standard => exact direct_iff ErrorIdentity.ready rfl
  | customValue => exact custom_iff
  | fallback => exact exists_congr fun _ => fallback_iff

theorem approved_iff : approved dynamic p = true ↔ Observed dynamic p :=
  AggregateTarget.approved_iff.trans observed_iff.symm

def Pass (dynamic : Bool) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed dynamic p

theorem pass_iff {strict src} : Pass dynamic strict src ↔ AggregateTarget.Pass dynamic strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,observed_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,observed_iff.mpr ran⟩

theorem verified {raw header body : String} {ts p dynamic}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) : Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass dynamic strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved dynamic p = true :=
  AggregateTarget.Pass.replay (pass_iff.mp ok)

end JsProof.Test262.AggregateTargetComposition

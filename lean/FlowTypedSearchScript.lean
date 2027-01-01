import FlowTypedSearchLength
import FlowTypedArrayVisitsChecks

/-!
Factories, typed constructors and search sites retain the helper's
order. Only the all-factories profile excludes the immutable option.
Fresh sites are independent, and queries at one site share the bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}
open TypedArrays (Element Witness)
open TypedArrayFamily (Features Family Factory Visits)
open DataViews (Bytes)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {f : Factory} {le : Bool} {family : Family} {data : Data}
  {mem : Bytes} {site : Site} {sites : List Site} {pr : TypedSearch.Program} {strict : Bool}


open TypedArrayVisits (Across across_iff each)

def callback (pr : TypedSearch.Program) (host le : Bool) (env : Env)
    (f : Factory) (e : Element) : Code Unit Unit :=
  (mask e pr.hide).bind fun _ =>
    Flow.Series.compile (sitePlan env host pr.family e f le) pr.sites

def needs (pr : TypedSearch.Program) (le : Bool) (f : Factory) (e : Element) :=
  ∀ site ∈ pr.sites, SafeSite pr.family e f le site

theorem sites_iff :
    Sequence family host e f le sites ↔ ∀ s ∈ sites, Complete family host e f le s := by
  constructor
  · intro runs
    induction runs with
    | done => exact fun _ h => nomatch h
    | next one _ ih =>
      intro s m
      cases m with
      | head => exact one
      | tail _ a => exact ih s a
  · intro all
    induction sites with
    | nil => exact .done
    | cons s ss ih => exact .next (all _ (.head _)) (ih fun x h => all x (.tail _ h))

theorem call_iff {env : Env} :
    Trace (callback pr host le env f e) () () () ↔
      (pr.hide = true → LengthEdits e) ∧
      ∀ s ∈ pr.sites, Trace (sitePlan env host pr.family e f le s) () () () := by
  rw [callback,followed,mask_iff,each]

theorem visit_iff :
    needs pr le f e ∧ (∀ env, Trace (callback pr host le env f e) () () ()) ↔
    Visit pr host le e f := by
  rw [Visit,sites_iff]
  constructor
  · rintro ⟨safe,run⟩
    exact ⟨(call_iff.mp (run idle)).1,fun s m =>
      complete_iff.mp ⟨safe s m,fun env => (call_iff.mp (run env)).2 s m⟩⟩
  · rintro ⟨mask,all⟩
    exact ⟨fun s m => (complete_iff.mpr (all s m)).1,
      fun env => call_iff.mpr ⟨mask,fun s m => (complete_iff.mpr (all s m)).2 env⟩⟩

theorem table_iff {half : Bool} {fs : List Factory} :
    Across (needs pr le) (callback pr host le) (pr.family.elements half) fs ↔
    Factories pr host half le fs := by
  rw [across_iff (good:=fun f k => Visit pr host le k f) (fun _ _ => visit_iff)]
  refine ⟨ordered,?_⟩
  intro all
  induction all with
  | done => exact fun _ h => nomatch h
  | next one _ ih =>
    intro f m
    cases m with
    | head => exact one
    | tail _ h => exact ih f h

def File (host : Bool) (pr : TypedSearch.Program) : Prop :=
  host = pr.mode.host ∧ pr.sites.isEmpty = false ∧ (host = true → pr.sites.length = 1) ∧
  ∀ flags : Features, (pr.mode = .all → flags.immutable = false) → ∀ half le,
    Across (needs pr le) (callback pr host le) (pr.family.elements half) (pr.mode.factories flags)

theorem file_iff : File host pr ↔ Passed host pr :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,nonempty.mp b,c,fun f m h l => table_iff.mp (d f m h l)⟩,
   fun ok => ⟨ok.hooked,nonempty.mpr ok.nonempty,ok.calls,
    fun f m h l => table_iff.mpr (ok.all f m h l)⟩⟩

theorem validated (ok : check host pr = true) : File host pr :=
  file_iff.mpr (TypedSearch.verified ok)

end JsProof.Test262.TypedSearchComposition

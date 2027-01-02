import FlowTypedTransformTrials

/-! Bind plain and compareArray variants to the same parsed source.
When a table is present, run the dense outer Array.forEach in addition
to all typed trials for the selected element family. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open TypedAnswerComposition (Input made_iff each_iff)
open TypedCtorNewComposition (acquire)
open TypedTransferPlans (Direct direct_iff)
open Objects.ArrayCallback.Dense (ops request events)
open Flow.Callback.Profile (execute)

def Rows (area : Area) (p : TypedTransform.Program) :=
  ∀ rows g, p.calls = .iterate rows g →
    let action := ops noCall 1 (accepts area p g)
    Flow.VM.Trace (Flow.Callback.Profile.machine action).expand
      (Flow.VM.start (execute action (request 0 1)) ⟨table rows,[]⟩)
      (Flow.VM.start (.done (.ok .undef)) ⟨table rows,(events 0 1 0 rows).reverse⟩)

theorem rows_iff : Rows area p ↔ Outer area p :=
  forall_congr' fun rows => forall_congr' fun g => forall_congr' fun _ =>
    Flow.VM.execution_iff.trans (@Flow.Callback.Profile.executes_iff Unit
      (ops noCall 1 (accepts area p g)) (request 0 1) (table rows)
      ⟨.normal .undef,table rows,events 0 1 0 rows⟩)

def Run (area : Area) (p : TypedTransform.Program) (le : Bool) (f : Factory) (e : Element) :=
  let s := p.seed.source.sample e
  ∃ mem, Input p.seed.source e f le mem ∧ TypedStorage.Image (s.snapshot e f le mem) p.xs ∧
    Trials area (s.snapshot e f le mem) p.xs (s.request.layout e f)
      (s.request.capacity e) p.calls.trials

theorem run_iff :
    (Trace (acquire e p.seed.source) () () () ∧ Run area p le f e) ↔ Executed area p e f le := by
  constructor
  · rintro ⟨prepared,mem,initialized,image,runs⟩
    exact ⟨mem,made_iff.mp ⟨prepared,initialized⟩,TypedStorage.image_iff.mp image,trials_iff.mp runs⟩
  · rintro ⟨mem,made,image,runs⟩
    obtain ⟨prepared,bytes⟩ := made_iff.mpr made
    exact ⟨prepared,mem,bytes,TypedStorage.image_iff.mpr image,trials_iff.mpr runs⟩

def Checked (area : Area) (p : TypedTransform.Program) :=
  p.calls.trials.isEmpty = false ∧ Rows area p ∧
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (fun _ e => acquire e p.seed.source) (Run area p le)
      (p.family.elements half) flags.factories

theorem checked_iff : Checked area p ↔ Passed area p := by
  rw [Checked,rows_iff]
  constructor
  · rintro ⟨p1,h,all⟩
    refine ⟨p1,h,?_⟩
    intro flags guard half le
    rw [each_iff]
    exact (direct_iff (fun _ _ => run_iff)).mp (all flags guard half le)
  · intro old
    refine ⟨old.nonempty,old.outer,?_⟩
    intro flags guard half le
    exact (direct_iff (ok:=fun f e => Executed area p e f le)
      (fun _ _ => run_iff)).mpr (each_iff.mp (old.all flags guard half le))

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedTransform.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedTransform.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedTransformComposition

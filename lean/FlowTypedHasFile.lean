import FlowTypedHasOrdinary
import FlowTypedHasResume
import FlowTypedSetStoreHistory

/-! Check both the individual observations and the actual key sequence
for every selected factory, byte order and backing store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (build actual build_iff)

def ordinary (a : Snapshot) :=
  Flow.Events.compile (fun k => TypedStorage.has (S:=List Invocation) a k 4)
    [sub,foo,bar,key "baz",high]

theorem ordinary_run (ok : Pollution a) :
    Trace (ordinary a) installed [true,true,true,false,false] installed := by
  rw [Trace,Flow.VM.execution_iff,ordinary]
  refine Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp ok.subarray.2.2,?_,rfl⟩
  refine Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp ok.goodFoo.2.2,?_,rfl⟩
  refine Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp ok.goodBar.2.2,?_,rfl⟩
  refine Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp ok.missing.2.2,?_,rfl⟩
  exact Flow.Events.cons.mpr ⟨_,_,_,Flow.VM.execution_iff.mp ok.highIndex,.done,rfl⟩

def Seen (a : Snapshot) (p : TypedHas.Program) :=
  if p.proxy then Proxy a ∧ Trace (sequence a) start p.expected finalHeap
  else Pollution a ∧ Trace (ordinary a) installed p.expected installed

theorem results {W A : Type} {x : Code W A} {s u : W} {v z : A}
    (one : Trace x s v u) (two : Trace x s z u) : v = z := by
  rw [Trace,Flow.Linear.trace_iff] at one two
  exact congrArg Prod.fst (Option.some.inj (one.symm.trans two))

theorem seen_iff : Seen a p ↔ Oracle a p := by
  unfold Seen Oracle
  cases p.proxy with
  | true =>
    constructor
    · rintro ⟨run,seen⟩; exact ⟨proxy_iff.mp run,results seen (resumed run)⟩
    · rintro ⟨good,eq⟩
      have run := proxy_iff.mpr good
      exact ⟨run,eq.symm ▸ resumed run⟩
  | false =>
    constructor
    · rintro ⟨run,seen⟩; exact ⟨pollution_iff.mp run,results seen (ordinary_run run)⟩
    · rintro ⟨good,eq⟩
      have run := pollution_iff.mpr good
      exact ⟨run,eq.symm ▸ ordinary_run run⟩

def construct (e : Element) (f : Factory) :=
  assertResult (build (.via 1) e f) (actual (.via 1) e f)

def Checks (p : TypedHas.Program) (e : Element) (f : Factory) :=
  ∀ le data, Seen (projected e f le data) p

theorem observed_iff : (Trace (construct e f) () () () ∧ Checks p e f) ↔ Observed p e f := by
  rw [construct,assert_iff,build_iff]
  exact ⟨fun ⟨make,run⟩ => ⟨make.1,fun le data => seen_iff.mp (run le data)⟩,
    fun ok => ⟨⟨ok.make,rfl⟩,fun le data => seen_iff.mpr (ok.execution le data)⟩⟩

def Checked (p : TypedHas.Program) := TypedWindowComposition.Across p.family construct (Checks p)

theorem checked_iff : Checked p ↔ Passed p :=
  TypedWindowComposition.across_iff fun _ _ => observed_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedHas.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedHas.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedHasComposition

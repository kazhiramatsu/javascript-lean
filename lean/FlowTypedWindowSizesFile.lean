import FlowTypedWindowFile
import FlowTypedStorageGetter
import Test262TypedWindowSizes

/-! Observe length through its inherited getter. Empty results require
an absent index-zero descriptor even in an arbitrary enclosing heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowSizesComposition
open TypedWindow (output post rebase Setup Memory)
open TypedWindowComposition (Sheet sheet_iff Phases phases_iff select)
open TypedWindowSizes
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open TypedArrayIndexComposition (own own_iff)
variable {p : TypedWindowSizes.Program}

def Size (w : Witness) (n : Nat) :=
  TypedStorage.Returned (layout w) w.capacity .length (TypedArrayBrands.number n)

theorem size_iff {n : Nat} : Size w n ↔ Length w n := TypedStorage.returned_iff

def Missing (w : Witness) (le : Bool) (mem : Bytes) :=
  ∀ (S : Type) (h : Objects.Heap S),
    Trace (own ⟨w,le,mem⟩ h (Objects.Assign.indexKey 0)) () none ()

theorem missing_iff : Missing w le mem ↔ Absent w le mem :=
  forall_congr' fun _ => forall_congr' fun _ => Flow.Linear.Query.trace.trans own_iff

def Compared (p : TypedWindowSizes.Program) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (q : Request) :=
  let w := original p.input e f
  ∃ cut t, Phases p.input .absent e f le mem (p.row q) cut t ∧
    Size (output w cut q.method) p.expected.length ∧
    (p.expected = [] → Missing (output w cut q.method) le (post w cut (rebase mem) q.method))

theorem compared_iff :
    (Trace (select e (p.row q)) () () () ∧ Compared p e f le mem q) ↔
      Results p e f le mem q := by
  constructor
  · rintro ⟨get,cut,t,run,size,empty⟩
    exact ⟨cut,t,phases_iff.mp ⟨get,run⟩,size_iff.mp size,fun eq => missing_iff.mp (empty eq)⟩
  · rintro ⟨cut,t,ok,size,empty⟩
    obtain ⟨get,run⟩ := phases_iff.mpr ok
    exact ⟨get,cut,t,run,size_iff.mpr size,fun eq => missing_iff.mpr (empty eq)⟩

def Checked (p : TypedWindowSizes.Program) :=
  Sheet p.input p.requests (fun e _ q => select e (p.row q)) (Compared p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,sheet_iff (goal:=Results p) (fun _ _ _ _ _ => compared_iff)]
  exact ⟨fun ⟨live,run⟩ => ⟨live,run⟩,fun hit => ⟨hit.nonempty,hit.run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedWindowSizes.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedWindowSizes.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWindowSizesComposition

import FlowResizeFloatHooks

/-! Size the walk by the visible search window. No extra bound
on the parsed program is needed to recover the original checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open IteratorFloat (physical initial)
open Objects.ArraySearch (Trail Visits Snapshot answer)
variable {z : Trail Unit}

def lookup (p : IteratorFloat.Program) (a : Assertion) :=
  Flow.IndexSearch.run (methods p) p.ops a.request p.size

def Found (p : IteratorFloat.Program) (a : Assertion) (e : Element) (le : Bool)
    (h : Bytes) (z : Trail Unit) :=
  Trace (lookup p a) initial z initial ∧ Visits (p.query a) initial 0 z ∧
    Snapshot (p.query a) initial (physical p e le h) ∧
    z.result.map (answer a.method) = .normal (.primitive a.expected)

theorem bounded (visits : Visits (p.query a) initial 0 z) : z.keys.length ≤ p.size := by
  let w := (p.query a).window
  have bound : z.keys.length ≤ w.count - 0 := visits.bound
  rw [Nat.sub_zero] at bound
  have len : z.keys.length ≤ w.length := Nat.le_trans bound (Nat.sub_le ..)
  exact Nat.le_trans len (Nat.le_of_eq (IteratorFloat.captured p a))

theorem found_iff : Found p a e le h z ↔ IteratorFloat.Checked p a e le h z := by
  constructor
  · rintro ⟨ran,walked,observed,result⟩
    obtain ⟨execution,_,same⟩ := (Flow.IndexSearch.visits (models p)).mp ran
    exact ⟨execution,walked,observed,same,result⟩
  · intro ok
    exact ⟨(Flow.IndexSearch.visits (models p)).mpr
      ⟨ok.execution,bounded ok.traversed,ok.heap⟩,ok.traversed,ok.actual,ok.answer⟩

def assertion (p : IteratorFloat.Program) (a : Assertion) : Code (Objects.Heap Unit) Unit :=
  (lookup p a).bind fun z =>
    require (z.result.map (answer a.method) = .normal (.primitive a.expected)) (.done ())

theorem runs (ok : Found p a e le h z) : Runs machine (assertion p a) initial () initial :=
  Runs.bind_iff.mpr ⟨z,initial,Flow.VM.execution_iff.mp ok.1,require_iff.mpr ⟨ok.2.2.2,.done⟩⟩

def Observed (p : IteratorFloat.Program) (e : Element) (le : Bool) (h : Bytes)
    (xs : List Assertion) :=
  Trace (Flow.Series.compile (assertion p) xs) initial () initial ∧
    ∀ a ∈ xs, ∃ z, Found p a e le h z

theorem observed_iff :
    Observed p e le h checks ↔ IteratorFloat.Observed p e le h checks := by
  induction checks with
  | nil =>
    exact ⟨fun _ => .done,fun _ => ⟨Flow.VM.execution_iff.mpr .done,fun _ bad => nomatch bad⟩⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨trace,all⟩
      obtain ⟨z,first⟩ := all a (.head _)
      have tail : ∀ x ∈ xs, ∃ z, Found p x e le h z := fun x m => all x (.tail _ m)
      obtain ⟨middle,left,right⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp trace)
      have eq := (Flow.Linear.runs_iff.mp left).symm.trans (Flow.Linear.runs_iff.mp (runs first))
      cases (Prod.mk.inj (Option.some.inj eq)).2
      exact .step (found_iff.mp first) (ih.mp ⟨Flow.VM.execution_iff.mpr right,tail⟩)
    · intro old
      cases old with
      | step first tail =>
        have head := found_iff.mpr first
        obtain ⟨trace,all⟩ := ih.mpr tail
        refine ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
          ⟨_,runs head,Flow.VM.execution_iff.mp trace⟩),?_⟩
        intro x m
        cases m with
        | head => exact ⟨_,head⟩
        | tail _ hit => exact all x hit

end JsProof.Test262.ResizeFloat

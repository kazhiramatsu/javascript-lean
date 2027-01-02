import FlowResizeStableClosure
import FlowIndexedRead

/-! Re-read every result cell using the ordinary data-property path.
A mapper compares against the incremented element while a filter may
apply Number before comparing. Neither operation mutates the heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail State}
open Objects.Assign (indexKey lengthKey)
open Flow.IndexedRead (read check read_iff check_iff)
open IteratorStable (Compared Mapped)
variable {id : Nat} {ds : List Datum} {conv : Bool}

def filtered (id : Nat) (conv : Bool) : Nat → List Datum → Code Memory Unit
  | _,[] => .done ()
  | i,d::ds => (read id (indexKey i)).bind fun v =>
    require (converted conv v = some d) (filtered id conv (i+1) ds)

theorem filtered_iff :
    Runs machine (filtered id conv i ds) h () t ↔ Compared h id conv i ds ∧ h = t := by
  induction ds generalizing i with
  | nil =>
    rw [filtered,Runs.done_iff]
    exact ⟨fun x => ⟨.done,x.2⟩,fun x => ⟨rfl,x.2⟩⟩
  | cons d ds ih =>
    rw [filtered,Runs.bind_iff]
    constructor
    · rintro ⟨v,next,read,rest⟩
      obtain ⟨got,rfl⟩ := read_iff.mp read
      obtain ⟨eq,more⟩ := require_iff.mp rest
      obtain ⟨seen,last⟩ := ih.mp more
      exact ⟨.slot got eq seen,last⟩
    · rintro ⟨ok,eq⟩
      cases ok with
      | slot got same more => exact ⟨_,_,read_iff.mpr ⟨got,rfl⟩,require_iff.mpr ⟨same,ih.mpr ⟨more,eq⟩⟩⟩

def mapped (id : Nat) : Nat → List Datum → Code Memory Unit
  | _,[] => .done ()
  | i,d::ds => fetch (increment d) fun v =>
    (check id (indexKey i) (.primitive v)).bind fun _ => mapped id (i+1) ds

theorem mapped_iff :
    Runs machine (mapped id i ds) h () t ↔ Mapped h id i ds ∧ h = t := by
  induction ds generalizing i with
  | nil =>
    rw [mapped,Runs.done_iff]
    exact ⟨fun x => ⟨.done,x.2⟩,fun x => ⟨rfl,x.2⟩⟩
  | cons d ds ih =>
    rw [mapped,Flow.Linear.fetch_runs]
    constructor
    · rintro ⟨val,add,rest⟩
      obtain ⟨⟨⟩,next,hit,more⟩ := Runs.bind_iff.mp rest
      obtain ⟨got,rfl⟩ := check_iff.mp hit
      obtain ⟨seen,last⟩ := ih.mp more
      exact ⟨.slot add got seen,last⟩
    · rintro ⟨ok,eq⟩
      cases ok with
      | slot add got more =>
        exact ⟨_,add,Runs.bind_iff.mpr ⟨(),_,check_iff.mpr ⟨got,rfl⟩,ih.mpr ⟨more,eq⟩⟩⟩

end JsProof.Test262.ResizeStable

import FlowResizeAtLogical
import FlowResizeStableTyped
import FlowTypedRangeLookup

/-! TypeError and undefined are distinct observations: the first
requires the entry check to fail, while the second is the value of
a normal result with a successful conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAt
open IteratorResizeCallback (Memory concrete)
open IteratorResize (Buffer Region Image owner)
open IteratorSearch (Edit argument start closure update inert)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open GeneratorMeta (V)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate)
open Objects.Assign (lengthKey indexKey)
open Values (Datum Number)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s : Buffer} {r : Region} {b : Block}
  {h t : Memory} {i n : Nat} {v : V} {x : Number}
open IteratorAt (Context plain Shrink)
open IteratorRegrow (Views)
open IteratorResizeCallback (cells normalize emitted)
open TypedArrayResize (format)
open Objects.TypedArrays.Relative (CheckedAt)
open Objects.ArrayRange (index)
variable {a : Context} {vs : Views} {c : Shrink} {result : Objects.Completion V}
open TypedRangeComposition (member Linked)
open TypedRABAt (slot)
open ResizeStable (validate validate_iff)
variable {q : IteratorAt.Test} {d : Option Datum}

def LinkedAt (r : Region) (e : Element) (b : Block) :=
  Trace (member "at" slot e) () () () ∧
  Linked "at" slot ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size)

theorem linked_iff : LinkedAt r e b ↔ TypedRABAt.Dispatched r e b :=
  TypedRangeComposition.member_iff (name:="at") (m:=slot)
    (l:=⟨e,r.offset * e.bytes,r.count⟩) (cap:=.live b.size)

def Inspected (vs : Views) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : IteratorAt.Test) :=
  Image e le s b ∧ Helpers e ∧ ∃ value, Trace
    (borrowed (plain (vs.get q.view) e le b) (.primitive (.number q.relative))) root
      (.normal value) root ∧ normalize value = some q.wanted

theorem inspected_iff : Inspected vs e le s b q ↔ IteratorAt.Checked vs e le s b q := by
  constructor
  · rintro ⟨image,helper,value,run,seen⟩
    exact ⟨image,helpers_iff.mp helper,value,borrowed_iff.mp run,seen⟩
  · rintro ⟨image,helper,value,run,seen⟩
    exact ⟨image,helpers_iff.mpr helper,value,borrowed_iff.mpr run,seen⟩

def ordinaryLens (vs : Views) : ResizeSequence.Lens (IteratorAt.engine vs) where
  code _ s q := logical (vs.get q.view) s q.relative q.wanted
  inspect := Inspected vs
  realizes := inspected_iff
  runs := by
    rintro _ _ _ _ _ image ⟨_,_,v,ran,seen⟩
    exact logical_iff.mpr (Option.some.inj ((borrowed_result image ran).symm.trans seen))

def Returned (r : Region) (e : Element) (le : Bool) (b : Block) (x : Number)
    (d : Option Datum) :=
  let w := r.record e b
  let code := direct (plain r e le b) w.length (.primitive (.number x))
  match d with
  | none => Trace (validate w) () .typeError () ∧ Trace code root .typeError root
  | some y => Trace (validate w) () (.normal w) () ∧
    ∃ v, Trace code root (.normal v) root ∧ normalize v = some y

theorem returned_iff :
    Returned r e le b x d ↔ TypedRABAt.Answer r e le b x d := by
  constructor
  · intro ok
    cases d with
    | none => exact .invalid (validate_iff.mp ok.1) (direct_iff.mp ok.2)
    | some =>
      obtain ⟨accepted,v,run,seen⟩ := ok
      exact .normal (validate_iff.mp accepted) (direct_iff.mp run) seen
  · intro ok
    cases ok with
    | invalid denied fail => exact ⟨validate_iff.mpr denied,direct_iff.mpr fail⟩
    | normal accepted done seen =>
      exact ⟨validate_iff.mpr accepted,_,direct_iff.mpr done,seen⟩

def Checked (vs : Views) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : TypedRABAt.Query) :=
  let r := vs.get q.view
  Image e le s b ∧ Helpers e ∧ LinkedAt r e b ∧ Returned r e le b q.relative q.answer

theorem checked_iff {a : TypedRABAt.Query} :
    Checked vs e le s b a ↔ TypedRABAt.Inspected vs e le s b a :=
  ⟨fun ⟨im,fn,link,seen⟩ => ⟨im,helpers_iff.mp fn,linked_iff.mp link,returned_iff.mp seen⟩,
    fun h => ⟨h.image,helpers_iff.mpr h.helper,linked_iff.mpr h.lookup,returned_iff.mpr h.answer⟩⟩

end JsProof.Test262.ResizeAt

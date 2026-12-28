import Test262IteratorStableObserve

/-!
The ordinary callback machine reads a typed array length at entry
and uses the physical image for each event. A collector can allocate
and populate an output array, but none of these callbacks can change
the length, data or identity of the source view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)

open IteratorResizeCallback (selected concrete cells length_read exact_read species allocated)
open ArrayCallback (Loop Event)

variable {q : Query} {vs : Views} {s : Buffer} {b : Block}
  {e : Element} {le big : Bool} {out : Trail State}

def Query.length (q : Query) (vs : Views) (s : Buffer) := cells (vs.get q.view) s

theorem Query.bound (q : Query) (vs : Views) (s : Buffer) :
    q.length vs s ≤ s.size := by
  unfold Query.length cells
  cases hit : (vs.get q.view).length s.size with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_trans (Nat.le_add_left ..) (IteratorResize.room hit)

def Query.loop (q : Query) (vs : Views) (s : Buffer) (big : Bool) : Loop State :=
  ⟨q.ops vs s big,q.request,owner,q.length vs s,
    (q.method.allocation (q.length vs s)).map (fun _ => resultId)⟩

def Query.start (q : Query) (vs : Views) (s : Buffer) : Memory :=
  match q.method.allocation (q.length vs s) with
  | none => initial
  | some n => (initial.allocate (Arrays.build (some IteratorIndexed.arrayProto) n [])).2

theorem prepared (q : Query) (vs : Views) (big : Bool) (bound : s.size ≤ 8) :
    ArrayCallback.prepare (q.ops vs s big) initial q.request =
      some (.normal (q.loop vs s big),q.start vs s) := by
  have upper := Nat.le_trans (q.bound vs s) bound
  have n := Nat.le_trans upper (show 8 ≤ ArraySearch.limit from by decide)
  rw [ArrayCallback.captured (i:=owner) (t:=initial) (u:=initial) (v:=initial)
    (size:=ArrayFrom.index (q.length vs s)) (n:=ArraySearch.truncate (.ofNat (q.length vs s)))
    rfl rfl rfl,ArraySearch.length_nat n]
  have callable : (q.ops vs s big).callable initial q.request.callback = true := rfl
  unfold Query.loop Query.start
  cases allocation : q.method.allocation (q.length vs s) with
  | none => exact ArrayCallback.no_allocation callable allocation
  | some amount =>
    have room : amount ≤ Arrays.maxLength := by
      cases op : q.method <;> rw [op] at allocation <;> cases allocation
      · exact Nat.le_trans upper (by decide)
      · exact Nat.zero_le _
    apply ArrayCallback.species callable allocation
    change ArraySpecies.create species initial owner amount = _
    rw [allocated,ArrayFrom.arrayTarget,decide_eq_true (show (some amount).getD 0 ≤ _ from room)]
    rfl

theorem traverses (bound : s.size ≤ 8)
    (ok : ArrayCallback.Executes (q.ops vs s big) initial q.request out) :
    ArrayCallback.Visits (q.loop vs s big) (q.start vs s) (q.loop vs s big).begin 0 out := by
  cases ok with
  | typeError hit | thrown hit => rw [prepared _ _ _ bound] at hit;cases hit
  | ready hit visits => rw [prepared _ _ _ bound] at hit;cases hit;exact visits

theorem preserved (q : Query) (vs : Views) (image : Image e le s b) (h : Memory) :
    Image e le ((q.plan vs s).atState h.extra) b := by
  rw [Plan.atState]
  cases h.extra.resized <;> exact image

theorem captured (q : Query) (vs : Views) (image : Image e le s b) :
    q.length vs s = ((vs.get q.view).record e b).length.getD 0 :=
  (length_read image _).symm

def Seen (q : Query) (vs : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (ev : Event) :=
  let loop := q.loop vs s (format e).big
  ∃ h p pos, ArrayCallback.Prefix loop (q.start vs s) loop.begin 0 h p pos ∧
    pos < q.length vs s ∧ ev.index = loop.window.index pos ∧
    ev.slot = .normal (selected q.method (concrete (vs.get q.view) e le b ev.index))

theorem seen (image : Image e le s b)
    (run : ArrayCallback.Executes (q.ops vs s (format e).big) initial q.request out)
    {ev : Event} (mem : ev ∈ out.events) : Seen q vs s e le b ev := by
  obtain ⟨h,p,pos,tick,path,inside,ran,rfl⟩ := (traverses image.bound run).locate mem
  obtain ⟨slot,read,_,eq⟩ := ArrayCallback.tick_iff.mp ran
  let loop := q.loop vs s (format e).big
  have within : loop.window.index pos < loop.length :=
    ArraySearch.Window.within (w:=loop.window) (a:=pos) inside
  have small := Nat.lt_of_lt_of_le within
    (Nat.le_trans (q.bound vs s) (Nat.le_trans image.bound
      (show 8 ≤ Arrays.maxLength from by decide)))
  have probe := exact_read (p:=q.plan vs s) (h:=h) q.method (preserved q vs image h) small
  have slotEq := Option.some.inj (read.symm.trans probe)
  refine ⟨h,p,pos,path,inside,ArrayCallback.tick_index ran,?_⟩
  rw [eq,slotEq]
  rfl

theorem called (bound : s.size ≤ 8)
    (run : ArrayCallback.Executes (q.ops vs s big) initial q.request out)
    {ev : Event} (mem : ev ∈ out.events) {arg : Invocation} (hit : ev.call = some arg) :
    ∃ h t v index, q.invoke h arg = some t ∧
      input q.method.folds arg.args = some (v,index) ∧
      q.fn.result h v index = some t := by
  obtain ⟨h,t,fired⟩ := (traverses bound run).called mem hit
  obtain ⟨_,_,v,index,rest⟩ := invoked (q:=q) fired
  exact ⟨h,t,v,index,fired,rest⟩
end JsProof.Test262.IteratorStable

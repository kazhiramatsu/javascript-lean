import Test262IteratorResizeCallbackBytes

/-!
Connect the physical witnesses to each event of the shared callback
machine. The initial length is captured once. The loop's receiver and
method stay fixed even when a callback changes the backing store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

open ArrayCallback (Loop Event Progress)

def Case.length (c : Case) := cells c.view.region (written 4)

theorem Case.bound (c : Case) : c.length ≤ 4 := by
  unfold Case.length cells
  cases hit : c.view.region.length (written 4).size with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_trans (Nat.le_add_left ..) (IteratorResize.room hit)

def Case.loop (c : Case) (big : Bool) : Loop State :=
  ⟨c.ops big,c.request,owner,c.length,
     (c.method.allocation c.length).map (fun _ => initial.nodes.length)⟩

def Case.start (c : Case) : Memory :=
  match c.method.allocation c.length with
  | none => initial
  | some n => (initial.allocate (Arrays.build (some IteratorIndexed.arrayProto) n [])).2

theorem prepared (c : Case) (big : Bool) :
    ArrayCallback.prepare (c.ops big) initial c.request =
      some (.normal (c.loop big),c.start) := by
  have n := Nat.le_trans c.bound (show 4 ≤ ArraySearch.limit from by decide)
  rw [ArrayCallback.captured (i:=owner) (t:=initial) (u:=initial) (v:=initial)
    (size:=ArrayFrom.index c.length) (n:=ArraySearch.truncate (.ofNat c.length))
    rfl rfl rfl,ArraySearch.length_nat n]
  have callable : (c.ops big).callable initial c.request.callback = true := rfl
  unfold Case.loop Case.start
  cases allocation : c.method.allocation c.length with
  | none => exact ArrayCallback.no_allocation callable allocation
  | some amount =>
    have bound : amount ≤ Arrays.maxLength := by
      cases op : c.method <;> rw [op] at allocation <;> cases allocation
      · exact Nat.le_trans c.bound (by decide)
      · exact Nat.zero_le _
    apply ArrayCallback.species callable allocation
    change ArraySpecies.create species initial owner amount = _
    rw [allocated,ArrayFrom.arrayTarget,decide_eq_true (show (some amount).getD 0 ≤ _ from bound)]
    rfl

variable {c : Case} {big : Bool} {out : Trail State}

theorem traverses (ok : ArrayCallback.Executes (c.ops big) initial c.request out) :
    ArrayCallback.Visits (c.loop big) c.start (c.loop big).begin 0 out := by
  cases ok with
  | typeError hit | thrown hit => rw [prepared] at hit;cases hit
  | ready hit visits => rw [prepared] at hit;cases hit;exact visits

theorem Physical.event {e : Element} {le : Bool} {before after : Block}
    (both : Physical c e le before after)
    (run : ArrayCallback.Executes (c.ops (format e).big) initial c.request out)
    {event : Event} (mem : event ∈ out.events) :
    let q := c.loop (format e).big
    ∃ h s pos, ArrayCallback.Prefix q c.start q.begin 0 h s pos ∧
      pos < c.length ∧ event.index = q.window.index pos ∧
      event.slot = .normal (selected c.method
        (concrete c.view.region e le (phase before after h) event.index)) := by
  obtain ⟨h,s,pos,tick,path,inside,ran,rfl⟩ := (traverses run).locate mem
  obtain ⟨slot,read,_,eq⟩ := ArrayCallback.tick_iff.mp ran
  let q := c.loop (format e).big
  have within : q.window.index pos < c.length :=
    ArraySearch.Window.within (w:=q.window) (a:=pos) inside
  have small := Nat.lt_of_lt_of_le within (Nat.le_trans c.bound
    (show 4 ≤ Arrays.maxLength from by decide))
  have slotEq := Option.some.inj (read.symm.trans (both.probe h small))
  refine ⟨h,s,pos,path,inside,ArrayCallback.tick_index ran,?_⟩
  rw [eq,slotEq]

theorem Physical.called {e : Element} {le : Bool} {before after : Block}
    (both : Physical c e le before after)
    (run : ArrayCallback.Executes (c.ops (format e).big) initial c.request out)
    {event : Event} (mem : event ∈ out.events) {fn : Invocation}
    (called : event.call = some fn) :
    ∃ h z cell datum, (c.ops (format e).big).invoke h fn = some z ∧
      c.handler.cell fn.args = some cell ∧ normalize cell = some datum ∧
      z.1 = .normal (c.handler.answer.value (format e).big cell) ∧
      z.2.extra.logRev = datum::h.extra.logRev ∧
      (if h.extra.resized = false ∧ h.extra.logRev.length + 1 = c.change.after then
        Resizable.Resize 0 (phase before after h) (c.change.size*e.bytes) true
          (true,phase before after z.2)
       else phase before after h = phase before after z.2) := by
  obtain ⟨h,z,hit⟩ := (traverses run).called mem called
  obtain ⟨cell,v,rest⟩ := both.callback hit
  exact ⟨h,z,cell,v,hit,rest⟩
end JsProof.Test262.IteratorResizeCallback

import FlowTemporalMonthComputed

/-!
An object literal first allocates an empty holder and then defines the two
own year keys in source order. The array allocations between definitions use
the current heap. Neither definition walks the prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}


def define (i : ObjectId) (k : Key) (v : V) : Code S Unit :=
  .action (fun w => do
    let h ← TemporalMonth.define w.heap i k v
    return ((),{w with heap := h})) "could not define month table property"

theorem define_run {k : Key} (ok : TemporalMonth.define w.heap i k v = some t.heap)
    (slots : w.internal = t.internal) (sym : w.symbol = t.symbol) :
    Trace (define i k v) w () t := by
  rw [define,trace_iff,Flow.Runs.action_iff,ok]
  change some ((),{w with heap := t.heap}) = some ((),t)
  change some ((),World.mk t.heap w.internal w.symbol) = _
  rw [slots,sym]

theorem slot_push {o a : Object} (same : w.internal = t.internal)
    (size : w.heap.nodes.length = t.heap.nodes.length) :
    (w.push o none).internal = (t.push a none).internal := by
  have eq := congr (congrArg (fun (len : Nat) (old : ObjectId → Option Payload) =>
    fun j => if j = len then none else old j) size) same
  exact eq

def literal (r : TemporalMonth.Realm) (p : TemporalMonth.Program) : Code S (ObjectId × Nat × Nat) :=
  (TemporalWorld.allocate (empty r)).bind fun i =>
    (addRow r p.a).bind fun a =>
      seq (define i (indexKey p.a.year) (.object a)) <|
        (addRow r p.b).bind fun b =>
          seq (define i (indexKey p.b.year) (.object b)) (.done (i,a,b))

theorem literal_run (r : TemporalMonth.Realm) (ok : Bounds p) (w : World S) :
    let i := w.heap.nodes.length
    let a := i+1
    let b := i+2
    let t := Rows (w.push (table r p a b) none) r p
    Trace (literal r p) w (i,a,b) t := by
  let a := w.heap.nodes.length+1
  let b := w.heap.nodes.length+2
  let h := w.push (empty r) none
  let u := h.push (cells r p.a) none
  let v := (w.push (singleton r p a) none).push (cells r p.a) none
  let z := v.push (cells r p.b) none
  let t := Rows (w.push (table r p a b) none) r p
  have left := add_run h r ok.2.2.1.1
  have right := add_run v r ok.2.2.2.1
  have ca : h.heap.nodes.length = a := TemporalMonth.count w _
  have cb : v.heap.nodes.length = b := (TemporalMonth.count _ _).trans (congrArg (·+1) (TemporalMonth.count w _))
  rw [ca] at left
  rw [cb] at right
  have one : u.internal = v.internal := slot_push rfl
    ((TemporalMonth.count w _).trans (TemporalMonth.count w _).symm)
  have two : z.internal = t.internal := by
    apply slot_push
    · exact slot_push rfl ((TemporalMonth.count w _).trans (TemporalMonth.count w _).symm)
    · rw [TemporalMonth.count,TemporalMonth.count,TemporalMonth.count,TemporalMonth.count]
  refine bind_iff.mpr ⟨w.heap.nodes.length,h,trace_iff.mpr
    (TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩),bind_iff.mpr ⟨a,u,left,?_⟩⟩
  exact trace_iff.mpr (seq_iff.mpr
    ⟨v,trace_iff.mp (define_run (first w r p a) one rfl),Flow.Runs.bind_iff.mpr
      ⟨b,z,trace_iff.mp right,seq_iff.mpr
        ⟨t,trace_iff.mp (define_run (second w r a b ok) two rfl),.done⟩⟩⟩)

end JsProof.Test262.TemporalMonthComposition

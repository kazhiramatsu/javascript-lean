import Test262AtomicAgentInterleave
import Test262NumberText
import Test262BigIntRadix
import Test262Reflexivity

/-!
DoWait compares after ToInt32 or ToBigInt64. The mismatch path is independent of timeout. Atomics.store reports the input value before reading the changed cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open AtomicImmediate (Answer Delay choose clamp)

def fraction : Number := (Decimal.ofRatio false 2514 10).getD .nan

theorem converted :
    Decimal.Rounded false 2514 10 fraction ∧
    Objects.ArraySearch.truncate fraction = .natural 251 ∧
    AtomicImmediate.compared View.cells.layout 251 = 251 ∧
    clamp (.ofNat 200) = .positive (.ofNat 200) := by
  obtain ⟨n,dec⟩ := Decimal.ofRatio_total false 2514 (show 0 < 10 by decide)
  refine ⟨(Decimal.ofRatio_iff _ _ _ _).mp ?_,rfl,rfl,rfl⟩
  rw [fraction,dec]
  rfl

theorem render_number : NumberText.render (.ofNat 42) = some (ascii "42") := by kernel_rfl

theorem render_integer : BigIntRadix.Spells 10 42 (ascii "42") :=
  (BigIntRadix.render_iff ⟨by decide,by decide⟩).mp rfl

def spelling (v : View) :=
  if v.layout.big then BigIntRadix.render 10 42 else NumberText.spelling (.ofNat 42)

theorem spelled (v : View) : spelling v = ascii "42" := by
  have number := (NumberText.render_iff.mp render_number).1
  have integer := (BigIntRadix.render_iff ⟨by decide,by decide⟩).mpr render_integer
  unfold spelling
  rw [number,integer]
  split <;> rfl

def written (v : View) : Record :=
  ⟨⟨.write true (v.word 42),.discard⟩,0,⟨.write,42,42⟩⟩

def fill (v : View) := [written v,inspected v.layout 42]

theorem stored (v : View) :
    (written v).Checked v.format ∧
    v.format.box (written v).reply.result = (v.word 42).value ∧
    Ordered (fill v) := by
  have valid : (written v).Checked v.format := by
    cases v <;> exact ⟨AtomicCell.transfer_iff.mp rfl,rfl⟩
  refine ⟨valid,by cases v <;> rfl,?_⟩
  intro r member
  cases member with
  | head => rfl
  | tail _ tail => cases tail with
    | head => rfl
    | tail _ never => cases never

theorem changed (v : View) (little : Bool) :
    let a := v.data little
    let h := (written v).commit a zeros
    Serial v.format a (fill v) zeros h ∧ a.read h = 42 := by
  have prior : (v.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have width : (v.data little).width = v.format.width := by cases v <;> rfl
  have seen := Record.observes (stored v).1 width prior
  exact ⟨.cons prior (stored v).1 (.cons seen ⟨.read,rfl⟩ .nil),seen⟩

theorem mismatch (v : View) (timeout : Delay) :
    AtomicCell.integer v.format (v.word 0) = some 0 ∧
    choose (AtomicImmediate.compared v.layout 0) (inspected v.layout 42).reply.result timeout =
      some .mismatch := by
  cases v <;> exact ⟨rfl,rfl⟩

def reads := [inspected View.cells.layout 0,inspected View.cells.layout 0]

theorem untouched (little : Bool) :
    Serial View.cells.format (View.cells.data little) reads zeros zeros ∧ Ordered reads := by
  have first : (View.cells.data little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  refine ⟨.cons first ⟨.read,rfl⟩ (.cons first ⟨.read,rfl⟩ .nil),?_⟩
  intro r mem
  cases mem with
  | head => rfl
  | tail _ t => cases t with
    | head => rfl
    | tail _ never => cases never

theorem mismatches (d : Delay) :
    let actual := (inspected View.cells.layout 0).reply.result
    choose (AtomicImmediate.compared View.cells.layout 44) actual d = some .mismatch ∧
    choose (AtomicImmediate.compared View.cells.layout 251) actual d = some .mismatch :=
  ⟨rfl,rfl⟩

/-- atomicsHelper.safeBroadcast first constructs an independent one-word
view and calls the synchronous wait with an expected value of one. -/
theorem capability (big : Bool) :
    let l : Layout := ⟨big,true,1⟩
    AtomicAccess.access .wait l.target AtomicCell.firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    choose (AtomicImmediate.compared l 1) (inspected l 0).reply.result .infinity =
      some .mismatch := by
  cases big <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AtomicAgent

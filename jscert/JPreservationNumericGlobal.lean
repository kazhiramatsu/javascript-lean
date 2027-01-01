import JPreservationNumericAccess
import JPreservationPropertyUpdate

/-!
The same numeric operations on a sloppy eval binding go through the
ordinary global object, including descriptor lookup and the full put.
The frame preserves every other own property of the receiver.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

open Property (Current Frame root caller)
variable {word : Values.Text}

def GlobalAt (word : Values.Text) (st : St) (v : T) :=
  ∃ item, v = T.val item ∧ Current st word item

theorem global_access (cfg : Input) (keyEq : key.val = units word)
    (safe : word ≠ Script.Global.arguments) :
    Access cfg caller key false globalEnv (GlobalAt word)
      (fun s t => Frame s t root word) where
  trans := fun f g => f.trans g
  resolve := by
    rintro st v ⟨item,_,h⟩
    rw [keyEq]
    exact h.resolve
  lookup := by
    rintro st x ⟨item,eq,h⟩
    have same : item = .primitive (.number x) := (T.val.inj eq).symm
    subst item
    rw [keyEq]
    exact h.bound.read_data (key := HeapReplay.key h.name.1)
      h.present h.table.readable (.primitive (.number x)) false
  replace := by
    rintro st v ⟨item,_,h⟩ y
    obtain ⟨next,write,kept,updated⟩ :=
      h.write (cfg := cfg) (cx := caller) (strict := false)
        (item := .primitive (.number y)) safe (.primitive (.number y))
    rw [keyEq]
    exact ⟨next,write,kept,_,rfl,updated⟩

end JsProof.JSCert.Typed.Invariant.Numeric

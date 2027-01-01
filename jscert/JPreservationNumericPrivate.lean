import JPreservationNumericAccess

/-!
For strict eval, writes update only the fresh declarative environment.
This is strictly stronger than preservation of all live references.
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

structure PrivateFrame (addr : T) (s t : St) : Prop where
  objects : t.val.atN 0 = s.val.atN 0
  others : ∀ key, key ≠ addr →
    getKey (t.val.atN 1) key = getKey (s.val.atN 1) key
  allocation : ∀ {n}, Allocation s.val n → Allocation t.val n

theorem PrivateFrame.trans (p : PrivateFrame addr st mid) (q : PrivateFrame addr mid post) :
    PrivateFrame addr st post :=
  ⟨q.objects.trans p.objects,fun k h => (q.others k h).trans (p.others k h),
    fun h => q.allocation (p.allocation h)⟩

theorem private_access (cfg : Input) (free : Bool) {xs : List T}
    (mode : cx.val.atN 3 = flag strict) (stack : (cx.val.atN 0).args = addr :: xs) :
    Access cfg cx key strict addr (LocalAt cx addr key.val free) (PrivateFrame addr) where
  trans := fun f g => f.trans g
  resolve := (local_access (key := key) cfg free mode stack).resolve
  lookup := (local_access (key := key) cfg free mode stack).lookup
  replace := by
    rintro st v ⟨context,d,cell⟩ y
    have valid : Value st.val (num y) := .primitive (.number y)
    have put := cell.write (cfg := cfg) (cx := cx) valid strict
    have edit := cell.edited key.val (Local.mode free) (num y)
    obtain ⟨_,alloc⟩ := cell.state.allocation
    exact ⟨_,put,⟨edit.objects,fun _ ne => edit.other alloc ne,
      fun a => Local.allocation a cell.live _⟩,context.later put.frame,_,cell.install cell.name free valid⟩

end JsProof.JSCert.Typed.Invariant.Numeric

import JPreservationNumericCompound
import JPreservationLocalTest

/-!
Access through the current environment. The contract connects location
resolution, GetValue and PutValue in each state. The abstract frame is
instantiated by Later for a private binding, or by property-wise
noninterference for an existing global.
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

structure Access (cfg : Input) (cx : Ctx) (key : E .t_string) (strict : Bool)
    (addr : T) (holdsAt : St → T → Prop) (frame : St → St → Prop) : Prop where
  trans : ∀ {s t u}, frame s t → frame t u → frame s u
  resolve : ∀ {st v}, holdsAt st v → Resolution cfg st cx key.val strict addr
  lookup : ∀ {st x}, holdsAt st (num x) →
    Query cfg st cx .t_value (.node "spec_get_value" [reference addr key.val strict])
      (answer st.val (num x))
  replace : ∀ {st v}, holdsAt st v → ∀ y, ∃ next,
    Write cfg st cx (reference addr key.val strict) (num y) next ∧
    frame st next ∧ holdsAt next (num y)

def LocalAt (cx : Ctx) (addr key : T) (free : Bool) (st : St) (v : T) :=
  Context st.val cx.val ∧ ∃ record, Cell st.val addr record key free v

theorem local_access (cfg : Input) (free : Bool) {xs : List T}
    (mode : cx.val.atN 3 = flag strict) (stack : (cx.val.atN 0).args = addr :: xs) :
    Access cfg cx key strict addr (LocalAt cx addr key.val free)
      (fun s t => Later s.val t.val) where
  trans := fun f g => Later.trans f g
  resolve := by
    rintro st v ⟨context,d,cell⟩
    exact cell.shadows context mode stack
  lookup := by
    rintro st x ⟨_,d,cell⟩
    exact cell.get strict
  replace := by
    rintro st v ⟨context,d,cell⟩ y
    have valid : Value st.val (num y) := .primitive (.number y)
    have put := cell.write (cfg := cfg) (cx := cx) valid strict
    exact ⟨_,put,put.frame,context.later put.frame,_,cell.install cell.name free valid⟩

theorem Access.loaded (h : Access cfg cx key strict addr holdsAt frame)
    (seen : holdsAt st (num x)) :
    Loaded cfg st cx (Local.identifier key.val) st (reference addr key.val strict) st x :=
  ⟨(h.resolve seen).target,(h.resolve seen).place.state,.refl _,h.lookup seen⟩

theorem Access.read (h : Access cfg cx key strict addr holdsAt frame)
    (seen : holdsAt st (num x)) :
    Evaluation cfg st cx (Local.identifier key.val) st (num x) := by
  have l := (h.resolve seen).target
  exact ⟨l.state,l.context,l.source,l.typed,l.state,.refl _,.primitive (.number x),
    l.response.fetch l.source l.typed l.state (.reference l.reference) (h.lookup seen)⟩

end JsProof.JSCert.Typed.Invariant.Numeric

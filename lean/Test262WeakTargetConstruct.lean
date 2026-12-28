import Test262WeakTargetGetter

/-!
GetPrototypeFromConstructor is evaluated with the actual newTarget
as receiver. A non-object return selects the constructor's intrinsic
prototype in the same realm. A thrown getter never reaches allocation
of the weak object. Its updated public state passes to the catch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

def choose (b : Brand) : V → ObjectId
  | .object i => i
  | _ => proto b

def readPrototype (s : State) (id : ObjectId) : Option Result :=
  Objects.get (dispatch s) s.user.heap id protoKey (.object id) 1

def ReadPrototype (s : State) (id : ObjectId) :=
  Get (dispatch s) s.user.heap id protoKey (.object id) 1

def create (s : State) (x : String) (r : Request) : Option (Frame × State) := do
  guard (decide (x = s.destination))
  let (v,i,t) ← ready s r
  let (.normal protoValue,h) ← readPrototype t i | none
  let (a,u) ← WeakLife.allocate {t.user with heap := h} (choose r.brand protoValue) r.brand v
  let value ← WeakLife.output a
  return (⟨a,WeakLife.same true value⟩,{t with user := WeakLife.write u x value})

def Created (s : State) (x : String) (r : Request) (f : Frame) (z : State) :=
  x = s.destination ∧ ∃ v i t protoValue h a u value,
    Ready s r v i t ∧ ReadPrototype t i (.normal protoValue,h) ∧
    WeakLife.Allocated {t.user with heap := h} (choose r.brand protoValue) r.brand v a u ∧
    (∀ σ, (Weak.run σ a).1 = .normal value) ∧
    f = ⟨a,WeakLife.same true value⟩ ∧ z = {t with user := WeakLife.write u x value}

def abrupt (s : State) (r : Request) : Option State := do
  let (_,i,t) ← ready s r
  let (.throwValue (.object error),h) ← readPrototype t i | none
  verifyRead h error (key "constructor") (.object errorCtor)
  return {t with user := {t.user with heap := h}}

def Abrupt (s : State) (r : Request) (z : State) :=
  ∃ v i t id h, Ready s r v i t ∧
    ReadPrototype t i (.throwValue (.object id),h) ∧
    Failed t i t.user.heap (.object id) h ∧
    ClassBoxed.Data h id (key "constructor") (.object errorCtor) ∧
    z = {t with user := {t.user with heap := h}}

variable {s z : State} {x : String} {r : Request} {f : Frame}

theorem non_object (b : Brand) (v : V) (h : ∀ i, v ≠ .object i) : choose b v = proto b := by
  cases v with
  | object i => exact False.elim (h i rfl)
  | _ => rfl

theorem custom (b : Brand) (i : ObjectId) : choose b (.object i) = i := rfl

theorem created (ok : create s x r = some (f,z)) : Created s x r f z := by
  obtain ⟨_,check,more⟩ := unpack ok
  obtain ⟨⟨_,_,_⟩,input,more⟩ := unpack more
  obtain ⟨⟨out,_⟩,read,more⟩ := unpack more
  cases out with
  | normal =>
    obtain ⟨⟨_,_⟩,alloc,more⟩ := unpack more
    obtain ⟨_,result,done⟩ := unpack more
    cases done
    exact ⟨of_decide_eq_true (guarded check),_,_,_,_,_,_,_,_,prepared input,get_iff.mpr read,
      WeakLife.allocated alloc,WeakLife.known_output result,rfl,rfl⟩
  | _ => cases more

theorem caught (ok : abrupt s r = some z) : Abrupt s r z := by
  obtain ⟨⟨_,_,_⟩,input,more⟩ := unpack ok
  obtain ⟨⟨out,_⟩,read,more⟩ := unpack more
  cases out with
  | throwValue value =>
    cases value with
    | object =>
      obtain ⟨⟨⟩,checked,done⟩ := unpack more
      cases done
      exact ⟨_,_,_,_,_,prepared input,get_iff.mpr read,failure_origin (get_iff.mpr read),
        KeyedTable.verify_iff.mp checked,rfl⟩
    | _ => cases more
  | _ => cases more
end JsProof.Test262.WeakTarget

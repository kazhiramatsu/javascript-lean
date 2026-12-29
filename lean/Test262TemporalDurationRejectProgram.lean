import Test262TemporalDurationRejectItems

/-!
Three execution paths share the same method and receiver. Direct calls
evaluate the argument each time. The first forEach binds a prebuilt
object, the second a string used in a newly allocated options object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

inductive Body where
  | series (checks : List Assertion)
  | objects (shapes : List Shape) (fault : Fault)
  | overflow (modes : List Text) (test : Assertion)
  deriving Lean.ToExpr

structure Program where
  call : Call
  body : Body
  deriving Lean.ToExpr

def bounded (xs : List α) := !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength)

def good (c : Call) : Body → Bool
  | .series qs => !qs.isEmpty && qs.all (Assertion.ok c)
  | .objects as f => bounded as && as.all fun a => decide (outcome c.defaults a.fields = some f)
  | .overflow modes q => bounded modes && q.ok c && decide (c.updates = false)

def check (p : Program) := p.call.ok && good p.call p.body

def tryMode (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : Call) (i : ObjectId) (q : Assertion) (v : Text) (w t : World S) :=
  Direct strict r e fn c i (some v) q w t

def stringValue (s : Text) : V := .primitive (.text s)

open TemporalInfinity (Along Sequence ForEach loop sequenceAt)

def Run (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : Call) (i : ObjectId) (w : World S) : Body → World S → Prop
  | .series qs,t => Sequence (Direct strict r e fn c i none) qs w t
  | .objects as f,t => ∃ ys u, Gather r fn w as ys u ∧
      ForEach r Item.view (useItem strict r e c i f) ys u t
  | .overflow modes q,t => ForEach r stringValue (tryMode strict r e fn c i q) modes w t

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call} {x : V} {b : Body}

theorem small {xs : List α} (h : bounded xs = true) : xs.length ≤ Arrays.maxLength := by
  rw [bounded,Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem run (strict : Bool) (h : Context r e fn c i w) (ok : good c b = true) :
    ∃ t, Run strict r e fn c i w b t ∧ w.extendsHeap t := by
  cases b with
  | series qs =>
    rw [good,Bool.and_eq_true,Values.checked_all] at ok
    apply sequenceAt (p := 0)
    intro q mem u ext
    exact direct strict none (h.preserved ext) (ok.2 q mem)
  | objects as f =>
    rw [good,Bool.and_eq_true,Values.checked_all] at ok
    obtain ⟨ys,u,alloc,size,complete,ext⟩ :=
      gather (c := c) (f := f) (as := as) r fn w (fun a m => of_decide_eq_true (ok.2 a m))
    have len : ys.length ≤ Arrays.maxLength := by rw [size]; exact small ok.1
    obtain ⟨t,steps,out⟩ :=
      loop r true Item.view (alongItems strict (h.preserved ext) complete) len
    exact ⟨_,⟨_,_,alloc,steps⟩,World.append ext out⟩
  | overflow modes q =>
    rw [good,Bool.and_eq_true,Bool.and_eq_true] at ok
    have each : Along (tryMode strict r e fn c i q) modes w := by
      intro v _ u ext
      exact direct strict (some v) (h.preserved ext) ok.1.2
    exact loop r true stringValue each (small ok.1.1)

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (w : World S) (p : Program) :=
  ∃ i u t, TemporalInvalid.New r w p.call.input i u ∧ Context r e fn p.call i u ∧
    Run strict r e fn p.call i u p.body t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  Admitted p.call ∧ good p.call p.body = true ∧
    ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
      Global r e p.call.site w → Pristine r fn w → Executed strict r e fn w p

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true] at ok
  have legal := admitted ok.1
  refine ⟨legal,ok.2,?_⟩
  intro S r e fn w g clean
  obtain ⟨i,u,init,context,ext⟩ := setup legal g clean
  obtain ⟨t,ran,out⟩ := run strict context ok.2
  exact ⟨i,u,t,init,context,ran,World.append ext out⟩

theorem execution {p : Program} {strict} (h : Verified strict p) :
    ∃ r e fn, ∃ w : World Unit, Executed strict r e fn w p := by
  obtain ⟨r,e,fn,w,g,clean⟩ := possible p.call.site
  exact ⟨r,e,fn,w,h.2.2 Unit r e fn w g clean⟩

end JsProof.Test262.TemporalDurationReject

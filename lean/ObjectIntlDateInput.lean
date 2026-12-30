import ObjectIntlEndpoints

/-!
ECMA-402 (2026) §§11.3.3, 11.3.6 and 11.5.6. Scope this phase
to non-Temporal arguments. An omitted or undefined input uses
the current time. ToNumber and TimeClip precede every locale
pattern. A failed conversion preserves its own abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateInput
open Endpoints (Measure Converted convert)
variable {S A : Type}

abbrev Next (S A : Type) := Measure → Heap S → Option (Outcome S A)
def exception (p : ObjectId) (h : Heap S) : Outcome S A :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some p}).2)

def finish (p : ObjectId) (k : Next S A) (x : Measure) (h : Heap S) :=
  if x.bad then some (exception p h) else k x h

def argument (ops : Strings.Ops S) (p : ObjectId) (now : Values.Number)
    (v : Value) (h : Heap S) (k : Next S A) :=
  if v = .undef then finish p k (.instant now) h
  else Outcome.after (convert .date ops h v) (finish p k)

def run (slots : Slots) (self : Value) (ops : Strings.Ops S) (p : ObjectId)
    (now : Values.Number) (v : Value) (h : Heap S) (k : Next S A) :=
  enter slots Service.dateTime.name self [v] h fun _ _ t => argument ops p now v t k

variable {slots : Slots} {i : ObjectId} {ops : Strings.Ops S} {v : Value} {h t : Heap S}

theorem ready (yes : slots i Service.dateTime.name = true)
    (p : ObjectId) (now : Values.Number) (k : Next S A) :
    run slots (.object i) ops p now v h k = argument ops p now v h k :=
  accepts yes _

theorem conversion (given : v ≠ .undef) {x : Outcome S Measure}
    (read : Converted .date ops h v x) (p : ObjectId) (now : Values.Number)
    (k : Next S A) :
    argument ops p now v h k = x.bind (finish p k) := by
  have atValue : convert .date ops h v = some x := Strings.coerce_iff.mpr read
  rw [argument,ite_eq_right given,atValue];rfl

theorem invalid (given : v ≠ .undef) {x : Measure}
    (read : Converted .date ops h v (.normal x,t)) (bad : x.bad = true)
    (p : ObjectId) (now : Values.Number) (k : Next S A) :
    argument ops p now v h k = some (exception p t) := by
  rw [conversion given read]
  change finish p k x t = _
  rw [finish,ite_eq_left bad]

end JsProof.Objects.Intl.DateInput

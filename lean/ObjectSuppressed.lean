import ObjectResourceErrors
import ObjectConstructorRealm
import ObjectErrorField

/-! ECMA-262 draft §20.5.8.1.1. A constructor allocates its Error
before invoking ToString. The new object cannot escape to conversion
code. The interpreter checks this invariant before installing the
non-enumerable data properties. Extra engine-owned keys (e.g. stack)
are outside the observable projection. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Suppressed
open Resources (State Slots hidden errorKey suppressedKey)
open Values (Text)
open Outcome (after Follows)
open ErrorText (messageKey)

variable {S : Type}

structure Args where
  error : Value := .undef
  suppressed : Value := .undef
  message : Value := .undef
  deriving Repr, Lean.ToExpr

def empty (p : ObjectId) : Object := {prototype := some p}

def instanceData (p : ObjectId) (a : Args) (msg : Option Text) : Object :=
  let o := match msg with
    | none => empty p
    | some m => (empty p).put messageKey (hidden (.primitive (.text m)))
  (o.put errorKey (hidden a.error)).put suppressedKey (hidden a.suppressed)

theorem omitted (p : ObjectId) (a : Args) :
    instanceData p a none = Resources.wrapper p a.error a.suppressed := rfl

theorem layout (p : ObjectId) (a : Args) (msg : Option Text) :
    let o := instanceData p a msg
    o.prototype = some p ∧ o.own errorKey = some (hidden a.error) ∧
    o.own suppressedKey = some (hidden a.suppressed) ∧
    o.own messageKey = msg.map (fun m => hidden (.primitive (.text m))) ∧
    o.properties.map Prod.fst = msg.toList.map (fun _ => messageKey) ++ [errorKey,suppressedKey] := by
  cases msg <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def fresh (p : ObjectId) (h : State S) : ObjectId × State S :=
  let (i,t) := h.allocate (empty p)
  (i,{t with extra := {t.extra with
    errorData := fun j => if j = i then true else h.extra.errorData j}})

theorem marked (p : ObjectId) (h : State S) :
    let (i,t) := fresh p h
    h.node i = none ∧ t.node i = some (empty p) ∧ t.extra.errorData i = true ∧
      ∀ j o, h.node j = some o → t.node j = some o ∧ t.extra.errorData j = h.extra.errorData j := by
  have free := h.allocate_fresh (empty p)
  refine ⟨free,h.node_allocate _,ite_eq_left rfl,?_⟩
  intro j o hit
  have ne : j ≠ (h.allocate (empty p)).1 := by
    intro eq
    rw [eq,free] at hit
    cases hit
  exact ⟨Heap.allocate_preserves hit _,ite_eq_right ne⟩

def finish (i p : ObjectId) (a : Args) (msg : Option Text) (t : State S) :
    Option (Outcome (Slots S) ObjectId) :=
  if t.node i = some (empty p) ∧ t.extra.errorData i = true then
    some (.normal i,t.setNode i (instanceData p a msg))
  else none

def Installed (i p : ObjectId) (a : Args) (msg : Option Text)
    (t : State S) (out : Outcome (Slots S) ObjectId) : Prop :=
  t.node i = some (empty p) ∧ t.extra.errorData i = true ∧
  out = (.normal i,t.setNode i (instanceData p a msg))

theorem finish_iff {i p a msg} {t : State S} {out} :
    finish i p a msg t = some out ↔ Installed i p a msg t out := by
  rw [finish]
  split
  next h =>
    exact ⟨fun ok => ⟨h.1,h.2,(Option.some.inj ok).symm⟩,
      fun ⟨_,_,eq⟩ => congrArg some eq.symm⟩
  next h =>
    exact ⟨fun eq => (by cases eq),fun ⟨node,tag,_⟩ => False.elim (h ⟨node,tag⟩)⟩

theorem writes {i p a msg} {t u : State S} {result}
    (ok : Installed i p a msg t (result,u)) :
    result = .normal i ∧ u.node i = some (instanceData p a msg) ∧ u.extra = t.extra ∧
      ∀ j, j ≠ i → u.node j = t.node j := by
  obtain ⟨node,_,e⟩ := ok
  cases e
  exact ⟨rfl,Heap.node_setNode node _,rfl,fun _ ne => Heap.node_setNode_other t ne _⟩

def populate (ops : Strings.Ops (Slots S)) (p : ObjectId) (a : Args) (h : State S) :
    Option (Outcome (Slots S) ObjectId) :=
  let (i,t) := fresh p h
  if a.message = Value.undef then finish i p a none t
  else after (Strings.toText ops t a.message) (fun s => finish i p a (some s))

def Initialized (ops : Strings.Ops (Slots S)) (p : ObjectId) (a : Args)
    (h : State S) (out : Outcome (Slots S) ObjectId) : Prop :=
  let (i,t) := fresh p h
  if a.message = .undef then Installed i p a none t out
  else Follows (Strings.Coerced ops t a.message .string ops.codec.asText)
    (fun s => Installed i p a (some s)) out

theorem populate_iff {ops : Strings.Ops (Slots S)} {p a h out} :
    populate ops p a h = some out ↔ Initialized ops p a h out := by
  unfold populate Initialized
  cases fresh p h
  simp only
  split
  · exact finish_iff
  · exact Outcome.after_iff (fun _ => Strings.coerce_iff) (fun _ _ => finish_iff)

theorem thrown {ops : Strings.Ops (Slots S)} {p} {a : Args} {h err u}
    (present : a.message ≠ .undef)
    (error : Strings.toText ops (fresh p h).2 a.message = some (.throwValue err,u)) :
    populate ops p a h = some (.throwValue err,u) := by
  rw [populate]
  cases eq : fresh p h with
  | mk i t =>
    rw [eq] at error
    simp only [ite_eq_right present]
    exact Outcome.abort error _

end JsProof.Objects.Suppressed

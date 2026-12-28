import ObjectBoundForward
import Test262RegExpReplacementRealm

/-! Dynamic ToString. A call through the bound target must read
the original receiver's source and flags even if its own toString
was replaced. The flags getter presents them in spec order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplacementRendering
open Objects
open Values (Text)
open RegExpDisplay (Render)
open RegExpRecompile (Machine original codes ReadsFlags ReadsSource displayId)
open StringScripts (World State)
open RegExpTemplate (text)
open Strings.Replacement (Request)

def display (render : Render) (m : Machine) (i : ObjectId) : Option Text := do
  let p ← m.slots i
  if RegExpSource.native m.heap i && RegExpRecompile.ports m i then
    let s := RegExpRecompile.Projection.value render (original p) .display
    if Strings.allowed s then return s
  none

def Displayed (render : Render) (m : Machine) (i : ObjectId) (s : Text) :=
  ∃ p, m.slots i = some p ∧ ReadsSource m i (original p) ∧ ReadsFlags m i (original p) ∧
    s = RegExpQuotation.wrap (render (original p)) (codes (original p)) ∧ Strings.allowed s = true

theorem displayed (ok : display render m i = some s) : Displayed render m i s := by
  obtain ⟨p,slot,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next good =>
    obtain ⟨native,flags⟩ := Bool.and_eq_true_iff.mp good
    dsimp only at more
    split at more
    next allowed =>
      cases more
      exact ⟨p,slot,RegExpRecompile.readsSource slot native,RegExpRecompile.readsFlags _ flags,rfl,allowed⟩
    next => cases more
  next => cases more

def builtin (render : Render) (m : Machine) : BoundForward.Call State :=
  fun h fn self args => do
    if fn = displayId ∧ args = [] then
      let .object i := self | none
      return (.normal (text (← display render {m with heap := h} i)),h)
    else none

structure Override where
  arrow : ObjectId
  bound : ObjectId
  old : BoundForward.Binding

def tick (h : World) := {h with extra.ticks := "toString" :: h.extra.ticks}

def call (render : Render) (m : Machine) (op : Option Override) (h : World)
    (fn self : Objects.Value) (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  let .object f := fn | none
  match op with
  | some a =>
    if f = a.arrow then a.old.invoke (builtin render m) (tick h) .undef []
    else builtin render m h f self args
  | none => builtin render m h f self args

theorem captured {o : Override} (bound : o.old = ⟨displayId,.object i,[]⟩)
    (ready : display render {m with heap := tick h} i = some s) :
    call render m (some o) h (.object o.arrow) self args = some (.normal (text s),tick h) := by
  change (if o.arrow = o.arrow then _ else _) = _
  rw [ite_eq_left rfl,bound]
  change (display render {m with heap := tick h} i).bind _ = _
  rw [ready]
  rfl

def callable (op : Option Override) (h : World) (v : Objects.Value) :=
  decide (v = .object displayId) || op.any (fun a => decide (v = .object a.arrow)) ||
    StringFlags.callable h v

def scope (m : Machine) (i : ObjectId) : StringFlags.Scope :=
  match m.slots i with
  | none => {}
  | some p => RegExpRecompile.scope i (original p)

def lib (render : Render) (m : Machine) (op : Option Override) (i : ObjectId) :
    Strings.Protocol.Ops State :=
  {StringFlags.ops (scope m i) with
    strings.conversion.call := call render m op
    strings.conversion.callable := callable op
    primitiveGet := StringCallback.primitiveGet}

def request (all : Bool) (subject : Text) (find replacement : Objects.Value) : Request :=
  ⟨if all then .all else .once,text subject,find,replacement⟩

def invoke (render : Render) (m : Machine) (op : Option Override) (i : ObjectId)
    (all : Bool) (subject : Text) (find replacement : Objects.Value) : Option (Text × Machine) := do
  let t ← StringTrim.locate (method all) m.heap (text subject)
  let trace ← Strings.Replacement.dispatch .es2025 (lib render m op i)
    (request all subject find replacement) t
  let .normal s := trace.result | none
  return (s,{m with heap := trace.heap})

def Called (render : Render) (m : Machine) (op : Option Override) (i : ObjectId)
    (all : Bool) (subject : Text) (find replacement : Objects.Value) (s : Text) (u : Machine) :=
  ∃ t trace, StringMethodLoan.Resolved (method all) m.heap (text subject) t ∧
    Strings.Replacement.Dispatched .es2025 (lib render m op i) (request all subject find replacement)
      t trace ∧ trace.result = .normal s ∧ u = {m with heap := trace.heap}

theorem called (ok : invoke render m op i all subject find replacement = some (s,u)) :
    Called render m op i all subject find replacement s u := by
  obtain ⟨t,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨trace,ran,done⟩ := Assign.bind_some_iff.mp more
  split at done
  next norm => cases done;exact ⟨t,trace,StringTrim.located found,
    Strings.Replacement.dispatch_iff.mp ran,norm,rfl⟩
  next => cases done

end JsProof.Test262.RegExpReplacementRendering

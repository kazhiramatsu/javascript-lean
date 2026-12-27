import Test262ClassPrivateEvalActivation

/-!
The first class element is initialized by the existing class
machine. The following field runs the direct eval with the resulting
receiver and the same lexical environment. If the initializer uses a
comma expression its final read observes the heap after the setter.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

def Initializer.activation (f : Initializer) (cls : Fresh.ClassInfo) (id : ObjectId) :
    Activation :=
  ⟨f.code,true,⟨cls.cls.ctor,cls.cls.proto,cls.env,none,none⟩,id,[]⟩

def Initializer.run (f : Initializer) : Option (List Event) := do
  let (info,initial) ← Fresh.evaluate {} none [] none ⟨[f.slot],none⟩
  let (id,ready) ← Fresh.create initial info
  let (value,next) ← checkValue (f.activation info id) ready f.thenRead
  let h ← define next.heap id f.field (.fresh (.primitive value))
  let result ← Fresh.getValue {next with heap := h} id f.field
  if result = .primitive f.expect then some [.same f.expect f.expect] else none

def Initializer.Passed (f : Initializer) (events : List Event) : Prop :=
  ∃ info initial id ready value next h,
    Fresh.build {} none [] none ⟨[f.slot],none⟩ = some (info,initial) ∧
    info.env = [⟨info.cls.ctor,Fresh.names [f.slot]⟩] ∧ Fresh.Created initial info id ready ∧
    Checked (f.activation info id) ready f.thenRead value next ∧
    define next.heap id f.field (.fresh (.primitive value)) = some h ∧
    Fresh.getValue {next with heap := h} id f.field = some (.primitive f.expect) ∧
    events = [.same f.expect f.expect]

theorem Initializer.passed {f : Initializer} {events} (ok : f.run = some events) :
    f.Passed events := by
  rw [run] at ok
  obtain ⟨⟨info,initial⟩,start,ok⟩ := splitBind ok
  obtain ⟨⟨id,ready⟩,built,ok⟩ := splitBind ok
  obtain ⟨⟨value,next⟩,ran,ok⟩ := splitBind ok
  obtain ⟨h,stored,ok⟩ := splitBind ok
  obtain ⟨result,read,ok⟩ := splitBind ok
  change (if result = .primitive f.expect then some [Event.same f.expect f.expect] else none) =
    some events at ok
  split at ok
  · rename_i yes
    cases ok
    rw [yes] at read
    have made := (Fresh.evaluated start).1
    exact ⟨info,initial,id,ready,value,next,h,made,(Fresh.lexical made).2.2.1,Fresh.created built,
      checked ran,stored,read,rfl⟩
  · cases ok
end JsProof.Test262.Classes.PrivateEval

import Test262StringOverride

/-! Closed user methods instantiated on a literal, a function or an
ordinary prototype. A hoisted declaration has an identity before
execution reaches the return statement. The returned function is an
object and permits ordinary conversion to continue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringCustom
open Objects
open StringScripts (World State getter)
open StringOverride (declare Declared)
open Values (Text)

inductive Code where
  | closed (body : StringSplitOrder.Body)
  | localFunction
  deriving Lean.ToExpr

abbrev Methods := List (ObjectId × Code)

def find (ms : Methods) : Objects.Value → Option Code
  | .object i => (ms.find? (fun pair => pair.1 == i)).map Prod.snd
  | _ => none

def invoke (h : World) : Code → Outcome State Objects.Value
  | .closed body => StringSplitOrder.invoke h body
  | .localFunction =>
    let (fn,_,t) := declare h
    (.normal (.object fn),t)

def call (ms : Methods) (h : World) (fn receiver : Objects.Value)
    (args : List Objects.Value) :=
  match find ms fn with
  | some method => some (invoke h method)
  | none => StringOverride.call [] h fn receiver args

def realm (ms : Methods) : Strings.Creation.Realm State :=
  {StringCreation.realm with
    ops.conversion.callable := fun h v => (find ms v).isSome || StringOverride.callable [] h v
    ops.conversion.call := call ms}

theorem entered (hit : find ms fn = some c) (h : World) (r : Objects.Value) :
    (realm ms).ops.conversion.callable h fn = true ∧
    (realm ms).ops.conversion.call h fn r [] = some (invoke h c) := by
  change ((find ms fn).isSome || StringOverride.callable [] h fn) = true ∧ call ms h fn r [] = _
  rw [call,hit]
  exact ⟨rfl,rfl⟩

theorem hoisted (hit : find ms fn = some .localFunction) (h : World) (r : Objects.Value) :
    ∃ i p t, (realm ms).ops.conversion.call h fn r [] = some (.normal (.object i),t) ∧
      Declared h i p t ∧ h.node i = none ∧ (i ≠ p) := by
  have declaration := StringOverride.declared (h:=h) rfl
  exact ⟨_,_,_,(entered hit h r).2,declaration,declaration.1.1,declaration.1.2.1⟩

theorem thrown (hit : find ms fn = some (.closed (.throwText s))) (h : World) (r : Objects.Value) :
    (realm ms).ops.conversion.call h fn r [] = some (.throwValue (.primitive (.text s)),h) :=
  (entered hit h r).2

structure Member where
  key : Key
  code : Code
  deriving Lean.ToExpr

structure Frame where
  heap : World
  methods : Methods := []

def install (mode : Strings.Member.Mode) (i : ObjectId) (f : Frame) :
    List Member → Option Frame
  | [] => some f
  | p :: ps => do
    let (fn,_,t) := declare f.heap
    let u ← Strings.Member.write getter t i p.key (.object fn) mode
    install mode i ⟨u,(fn,p.code) :: f.methods⟩ ps

inductive Installed (mode : Strings.Member.Mode) (i : ObjectId) :
    Frame → List Member → Frame → Prop where
  | done : Installed mode i f [] f
  | step {f : Frame} {p : Member} : Declared f.heap fn proto t →
      Strings.Member.Wrote getter t i p.key (.object fn) mode u →
      Installed mode i ⟨u,(fn,p.code) :: f.methods⟩ ps last →
      Installed mode i f (p :: ps) last

theorem installed (ok : install mode i f ps = some t) : Installed mode i f ps t := by
  induction ps generalizing f with
  | nil => cases ok;exact .done
  | cons p ps ih =>
    obtain ⟨_,write,next⟩ := Assign.bind_some_iff.mp ok
    exact .step (StringOverride.declared rfl) (Strings.Member.write_iff.mp write) (ih next)

end JsProof.Test262.StringCustom

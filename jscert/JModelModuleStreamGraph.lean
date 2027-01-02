import JModelModuleGoalRead
import JModelModuleNamespaceRead
import FlowModuleEffects
import Test262DynamicStreams

/-!
Three distinct requests. Preserve the two x exports and match the
throwing body's own string literal only after actual linking and a
throw step. A parser failure does not produce a rejected promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamGraph
open Test262 Test262.DynamicStreams
open NamespaceRead (Passive Scalar)
open Flow (Runs System)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {caller : String} {a b c : Modules.File} {paths : Paths} {x : Results}
  {msg : Values.Text} {d : Values.Datum}

def throwMessage : Test262.Runtime.Tokens → Option Values.Text
  | [⟨.word "throw",_⟩,⟨.str text,false⟩,⟨.semi,_⟩] => some text
  | _ => none

def Failure (sys : System W Q R) (s : W) (caller : String) (c : Modules.File)
    (msg : Values.Text) :=
  (DynamicArgument.host caller c).valid c.name = true ∧
    Runs sys (GoalRead.readAs Modules.tokenizeModule throwMessage c.source) s msg s ∧
    ModuleEffectsComposition.Evaluated throwing [⟨c.name,msg⟩] c.name (some msg)

theorem failure_iff : Failure sys s caller c msg ↔ Thrown caller c msg := by
  rw [Failure,GoalRead.read_iff,and_iff_left rfl,ModuleEffectsComposition.evaluated_iff]
  have same : (Modules.tokenizeModule c.source >>= throwMessage) = parseThrow c.source := by
    rw [parseThrow]
    cases Modules.tokenizeModule c.source with
    | none => rfl
    | some ts =>
      rw [Option.bind_eq_bind,Option.bind_some,Option.bind_some]
      unfold throwMessage
      rfl
  rw [same]
  exact ⟨fun ⟨valid,read,ran⟩ => ⟨valid,read,ran,rfl⟩,
    fun h => ⟨h.valid,h.parsed,h.raised⟩⟩

def Exports (sys : System W Q R) (s : W) (caller : String) (a : Modules.File)
    (d : Values.Datum) :=
  ∃ m, Passive sys s caller a m ∧ Scalar m "x" d

theorem exports_iff : Exports sys s caller a d ↔ ∃ m, Exported caller a d m := by
  constructor
  · rintro ⟨m,loaded,seen⟩
    exact ⟨m,NamespaceRead.passive_iff.mp loaded,NamespaceRead.scalar_iff.mp seen⟩
  · rintro ⟨m,h⟩
    exact ⟨m,NamespaceRead.passive_iff.mpr h.loaded,NamespaceRead.scalar_iff.mpr h.value⟩

def Supplied (sys : System W Q R) (s : W) (caller : String) (a b c : Modules.File)
    (paths : Paths) (x : Results) :=
  Modules.distinct [caller,a.name,b.name,c.name] = true ∧
    Modules.Parse.ascii paths.first = some a.name ∧
    Modules.Parse.ascii paths.second = some b.name ∧
    Modules.Parse.ascii paths.last = some c.name ∧
    Exports sys s caller a x.first ∧ Exports sys s caller b x.second ∧
    Failure sys s caller c x.reason

theorem supplied_iff : Supplied sys s caller a b c paths x ↔ Graph caller a b c paths x := by
  rw [Supplied,exports_iff,exports_iff,failure_iff]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun h => ⟨h.unique,h.left,h.right,h.bad,h.first,h.second,h.last⟩⟩

end JsProof.JSCert.Registered.StreamGraph

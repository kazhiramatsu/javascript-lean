import JModelYieldControl
import Test262YieldLiteral

/-!
The client checks the actual iterator method and reads the fresh result fields in order. Only normal, heap-preserving lookups can supply a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)

def protocol : YieldControl.Protocol YieldLiteral.Op Memory :=
  ⟨YieldLiteral.host,YieldLiteral.make,Memory.iterator,
    fun m => YieldLiteral.read m m.iterator (key "next"), Memory.nextFn⟩

abbrev Task := GeneratorNext.PlanFor YieldLiteral.Op Memory
abbrev sys := YieldControl.system protocol.methods

variable {s t : YieldLiteral.State} {i : ObjectId} {m : Memory} {v done : V} {k : Key}

theorem read_iff : YieldLiteral.read m i k = some v ↔
    Get StringScripts.getter m.realm.heap i k (.object i) 3 (.normal v,m.realm.heap) := by
  refine ⟨YieldLiteral.got,fun g => ?_⟩
  rw [YieldLiteral.read,StringMutation.read_iff.mpr g]
  rfl

theorem call_iff :
    Runs sys (YieldControl.call protocol v) s i t ↔ YieldLiteral.Stepped s v i t := by
  rw [YieldControl.call_iff protocol.fits,YieldControl.Called]
  exact and_congr read_iff Iff.rfl

def load (i : ObjectId) (k : Key) : Task V :=
  .read fun s =>
    match YieldLiteral.read s.store i k with
    | some v => .done v
    | none => .blocked "result field"

theorem load_iff :
    Runs sys (load i k) s v t ↔ YieldLiteral.read s.store i k = some v ∧ s = t := by
  rw [load,Runs.read_iff]
  cases YieldLiteral.read s.store i k with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | some =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact .done

def fields (i : ObjectId) : Task (V × V) :=
  (load i (key "done")).bind fun d =>
    (load i (key "value")).bind fun x => .done (d,x)

theorem fields_iff :
    Runs sys (fields i) s (done,v) t ↔ YieldLiteral.Fields s.store i done v ∧ s = t := by
  rw [fields,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,early,tail⟩
    obtain ⟨b,rfl⟩ := load_iff.mp early
    obtain ⟨_,_,late,stop⟩ := Runs.bind_iff.mp tail
    obtain ⟨x,rfl⟩ := load_iff.mp late
    cases stop
    exact ⟨⟨read_iff.mp b,read_iff.mp x⟩,rfl⟩
  · rintro ⟨⟨b,x⟩,rfl⟩
    exact ⟨_,_,load_iff.mpr ⟨read_iff.mpr b,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,load_iff.mpr ⟨read_iff.mpr x,rfl⟩,.done⟩⟩

def advance (input : V) : Task (V × V) := (YieldControl.call protocol input).bind fields

theorem advance_iff {input : V} :
    Runs sys (advance input) s (done,v) t ↔
      ∃ i, YieldLiteral.Stepped s input i t ∧ YieldLiteral.Fields t.store i done v := by
  rw [advance,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,run,saw⟩
    obtain ⟨f,rfl⟩ := fields_iff.mp saw
    exact ⟨_,call_iff.mp run,f⟩
  · rintro ⟨i,run,f⟩
    exact ⟨i,t,call_iff.mpr run,fields_iff.mpr ⟨f,rfl⟩⟩

end JsProof.JSCert.Registered.LiteralClient

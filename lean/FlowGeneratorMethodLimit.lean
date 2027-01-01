import FlowGeneratorMethodFile

/-!
A small synthetic Script at the producer's first rejected length.
Each delegation takes a call, 14 load/drop pairs, a delegated return
and a drop. Eight such calls and four local pairs take 256 steps before
the final fallthrough. Both modes therefore need a 257th instruction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Action Definition)

set_option maxRecDepth 4096

def limitSource :=
  "function* f(){null;null;null;null;null;null;null;null;null;null;null;null;null;null;}" ++
  "function* g(){yield* f();yield* f();yield* f();yield* f();" ++
  "yield* f();yield* f();yield* f();yield* f();null;null;null;null;}" ++
  "assert.sameValue(g().next().done,true);"

def literals (n : Nat) : List Action := List.replicate n (.eval (.scalar (.leaf (.value .null))))

def inner : Definition := ⟨⟨.binding,"f"⟩,[],literals 14⟩

def outer : Definition :=
  ⟨⟨.binding,"g"⟩,[],List.replicate 8 (.eval (.pause (.delegate "f"))) ++ literals 4⟩

def nextOuter : Next := ⟨.direct ⟨outer.path,[]⟩,.value .undef⟩

def limitProgram : GeneratorMethod.Program :=
  ⟨[.define "f" [inner],.define "g" [outer],
    .same (.direct nextOuter .done) (.input (.value (.flag true)))]⟩

def before (strict : Bool) : Memory := {strict,definitions := [outer,inner]}

def atEntry (strict : Bool) : Running := ⟨before strict,outer.enter strict [],[]⟩

def atExit (strict : Bool) : Boundary := ⟨before strict,.completed,.normal ⟨.undef,true⟩⟩

theorem final_step (strict : Bool) :
    GeneratorMethod.drive 256 (atEntry strict) = none ∧
    GeneratorMethod.drive 257 (atEntry strict) = some (atExit strict) := by
  exact ⟨rfl,rfl⟩

theorem beyond_budget (strict : Bool) :
    limitProgram.run strict = none := by
  rfl

theorem no_check (m : GeneratorMethod.Modes) : GeneratorMethod.check m limitProgram = false := by
  rw [GeneratorMethod.check,beyond_budget,beyond_budget]
  cases m <;> rfl

def limitTokens : GeneratorMethod.Tokens :=
  match GeneratorMethod.lexAll limitSource with
  | .ok ts => ts
  | .error _ => []

theorem parsed_limit :
    GeneratorMethod.lexAll limitSource = .ok limitTokens ∧
    GeneratorMethod.parse limitTokens = some limitProgram := by
  exact ⟨rfl,rfl⟩

def observedEnd (strict : Bool) : GeneratorMethod.Report :=
  ⟨before strict,[.next .undef (atExit strict).result,.same (.primitive (.flag true)) (.primitive (.flag true))]⟩

theorem limit_trace (strict : Bool) : Trace strict limitProgram (observedEnd strict) := by
  let answer : GeneratorMethod.Reply := ⟨.undef,true⟩
  have inv : GeneratorMethod.Invoked (before strict) nextOuter
      ⟨.undef,.normal answer,before strict⟩ :=
    .delivered (s := .suspendedStart (outer.enter strict [])) (r := atExit strict) rfl rfl rfl
      (.start (GeneratorMethod.drive_sound (final_step strict).2))
  have same : GeneratorMethod.Step (before strict)
      (.same (.direct nextOuter .done) (.input (.value (.flag true)))) (observedEnd strict) :=
    .same (.direct inv (answer.read _)) (.input rfl) rfl
  have first : GeneratorMethod.Step {strict} (.define "f" [inner])
      ⟨{strict,definitions := [inner]},[]⟩ := .define
  have second : GeneratorMethod.Step {strict,definitions := [inner]} (.define "g" [outer])
      ⟨before strict,[]⟩ := .define
  exact trace_iff.mpr ⟨rfl,rfl,.cons first (.cons second (.cons same .nil)),rfl⟩

theorem limit_pass (strict : Bool) :
    Pass strict (script strict limitSource) ∧
    GeneratorMethod.Pass strict (script strict limitSource) := by
  have flow : Pass strict (script strict limitSource) :=
    ⟨_,_,lexedWith GeneratorMethod.lexAll (header := "") (body := limitSource)
      rfl rfl parsed_limit.1 strict,parsed_limit.2,_,limit_trace strict⟩
  exact ⟨flow,pass_iff.mp flow⟩

end JsProof.Test262.GeneratorMethodComposition

import FlowClassStringCustomFile

/-! A synthetic program assigns a throwing valueOf to an empty object. Its ordinary inherited toString succeeds before valueOf is needed. A different heap at declaration time could remove that prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open StringScripts (World proto getter)
open StringOverride (initial declare Declared)
open StringOverride.OverrideFlow (allocate)
open Objects.Conversion (valueOfKey)

def exampleBody : String :=
  "var o = {}; o.valueOf = function(){ throw 'x'; }; " ++
  "try { var y = new String(o); throw new Test262Error('fail'); } " ++
  "catch (e) { if (e !== 'x') { throw new Test262Error('wrong'); } }"

def exampleProgram : Program :=
  ⟨.literal [],[⟨valueOfKey,.closed (.throwText [120])⟩],.thrown [120]⟩

def parsedBody (s : String) : Option Program :=
  match lexAll s with
  | .ok ts => parse ts
  | _ => none

theorem example_parsed : parsedBody exampleBody = some exampleProgram := by rfl

def completion (o : Object) : Option (Objects.Completion Objects.Value) := do
  let (i,h) := initial.allocate o
  let f ← install .assignment i ⟨h,[]⟩ exampleProgram.writes
  let (result,_) ← invokeNew f i
  return result

theorem different_completions :
    completion (proto 0) = some (.normal (.object 41)) ∧
    completion {} = some (.throwValue (.primitive (.text [120]))) := ⟨rfl,rfl⟩

def alternate (o : Object) : Option World := do
  let (i,h) := initial.allocate o
  let f ← install .assignment i ⟨h,[]⟩ exampleProgram.writes
  let (result,t) ← invokeNew f i
  finish t exampleProgram.goal result

theorem example_original : check exampleProgram = false := by rfl

theorem example_alternate : (alternate {}).isSome = true := by rfl

end JsProof.Test262.StringCustom.CustomFlow

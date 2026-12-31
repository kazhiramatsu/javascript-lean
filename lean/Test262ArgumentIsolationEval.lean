import Test262ArgumentIsolationEvalCode

/-! Direct eval in an already strict function. No admitted eval code declares bindings. Its empty lexical layer delegates existing names to the current activation, including the activation-specific arguments binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

def codeText (m : Frame) : Option Text := do
  let .primitive (.text raw) ← DescriptorScripts.lookup m.heap "code" | none
  return raw

def runCode (c : Code) (m : Frame) : Option (V × Frame) := do
  let t ← ArgumentScripts.execute true false m c.body
  return (← c.output t,t)

def engine : EvalResult.Engine Code Frame where
  parse input := (recognize input language).map (.body false)
  eval direct strict c m := do
    guard (direct && strict)
    let (v,t) ← runCode c m
    return (.normal v,t)

def invokeEval (m : Frame) : Option (Text × V × Frame) := do
  let input ← codeText m
  let c ← recognize input language
  let (v,t) ← runCode c m
  return (input,v,t)

structure Evaluated (m : Frame) (input : Text) (v : V) (t : Frame) : Prop where
  localBinding : DescriptorScripts.lookup m.heap "code" = some (.primitive (.text input))
  exactSource : ∃ c ∈ language, input = ascii c.source ∧ Steps true false m c.body t ∧ c.output t = some v
  call : EvalResult.Performs engine true ⟨true,true⟩ (.primitive (.text input)) m (.normal v) t

theorem source_text {m input} (ok : codeText m = some input) :
    DescriptorScripts.lookup m.heap "code" = some (.primitive (.text input)) := by
  unfold codeText at ok
  obtain ⟨v,h,r⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | text => cases r; exact h
    | _ => cases r
  | _ => cases r

theorem effects {c m v t} (ok : runCode c m = some (v,t)) :
    Steps true false m c.body t ∧ c.output t = some v := by
  unfold runCode at ok
  obtain ⟨u,w,r⟩ := unpack ok
  obtain ⟨x,h,r⟩ := unpack r
  cases r
  exact ⟨ArgumentScripts.execute_iff.mp w,h⟩

theorem evaluated {m input v t} (ok : invokeEval m = some (input,v,t)) : Evaluated m input v t := by
  unfold invokeEval at ok
  obtain ⟨s,a,r⟩ := unpack ok
  obtain ⟨c,b,r⟩ := unpack r
  obtain ⟨⟨x,u⟩,ran,r⟩ := unpack r
  cases r
  obtain ⟨spelling,member⟩ := exact_match b
  refine ⟨source_text a,⟨c,member,spelling,effects ran⟩,
    .complete (text:=input) (directive:=false) (body:=c) (c:=.normal v) rfl rfl ?_ ?_⟩
  · change Option.map _ (recognize input language) = _
    rw [b];rfl
  · change (guard true >>= fun _ =>
        runCode c m >>= fun z => some (EvalResult.Completion.normal z.1,z.2)) = _
    rw [ran];rfl

theorem closed_gate (m : Frame) (s : Text) :
    EvalResult.perform engine false ⟨true,true⟩ (.primitive (.text s)) m = none := rfl

end JsProof.Test262.ArgumentIsolation

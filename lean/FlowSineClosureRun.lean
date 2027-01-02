import FlowSineClosureCall

/-!
Keep the global object as the continuation state. Function allocation
and evaluation receive private storage. Neither private name appears in
the global object. The numerical result is written to the existing cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SineClosureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Heap)
open GeneratorMeta (V key ascii)
open Values (Number Text)
open FunctionNewComposition (ordinary ordinary_eq)
open SineClosure (Approx Sample Computes sine wrap wrapper factory returned callback
  allocate builtins delta half difference global visible)
open Compound.BinaryArithmetic (sum quotient)
variable {strict wrapped : Bool} {impl : Approx} {x : Number} {s : Sample}
  {t : Object} {p : SineClosure.Program} {out : SineClosure.Result}

def trial (impl : Approx) (strict : Bool) : Code (Heap Unit) Sample :=
  create.bind fun ids => calculate impl strict ids.callback half

theorem trial_ok {impl s} (strict) (ok : Computes impl half s) :
    Trace (trial impl strict) builtins s allocate.memory := by
  rw [trial,bind_iff]
  exact ⟨_,_,created,sample strict true ok⟩

def inspect : Code Object Text := .read fun g =>
  match g.own (key "sinx") with
  | none => .done (ascii "undefined")
  | _ => .blocked "private name leaked"

theorem inspected (g) : effect inspect g = (visible g).map fun v => (v,g) := by
  rw [inspect,effect,visible]; cases g.own (key "sinx") <;> rfl

def run (impl : Approx) (strict : Bool) : Code Object SineClosure.Result :=
  inspect.bind fun first =>
  (isolate builtins (trial impl strict)).bind fun pair =>
  (EvalObject.put (key "__val") (wrap pair.1.result)).bind fun _ =>
  inspect.bind fun last => .read fun g => .done ⟨⟨first,last⟩,pair.1,g⟩

theorem completed {impl s} (strict) (ok : Computes impl half s) :
    Trace (run impl strict) (global .undef)
      ⟨SineClosure.hiddenName,s,global (wrap s.result)⟩ (global (wrap s.result)) := by
  rw [run,Trace,trace_iff,sequence,inspected,
    show visible (global .undef) = some (ascii "undefined") from rfl]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,isolate_eq,trace_iff.mp (trial_ok strict ok)]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [resume,EvalObject.put_eq,←SineClosure.write,SineClosure.installed]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,inspected];rfl

theorem run_iff : Trace (run impl strict) (global .undef) out t ↔
    SineClosure.run impl strict = some out ∧ t = out.after := by
  obtain ⟨z,ok,_⟩ := SineClosure.total impl half
  rw [Trace,trace_iff,trace_iff.mp (completed strict ok),SineClosure.completed strict ok]
  constructor
  · intro hit;cases hit;exact ⟨rfl,rfl⟩
  · rintro ⟨hit,rfl⟩;cases hit;rfl

theorem continuation {A : Type} {k : SineClosure.Result → Code Object A} {value} :
    Trace ((run impl strict).bind k) (global .undef) value t ↔
      ∃ out, SineClosure.run impl strict = some out ∧ Trace (k out) out.after value t := by
  rw [bind_iff]
  constructor
  · rintro ⟨out,u,ran,rest⟩
    obtain ⟨ok,rfl⟩ := run_iff.mp ran
    exact ⟨out,ok,rest⟩
  · rintro ⟨out,ok,rest⟩
    exact ⟨out,_,run_iff.mpr ⟨ok,rfl⟩,rest⟩

end JsProof.Test262.SineClosureComposition

import FlowClassStringPatternDirectStore

/-! The checker uses the concrete heap allocation branch at every
    site, including the repeated literal calls. The observational
    theorem leaves the old existential allocation witnesses explicit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternDirect.DirectFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringPattern (initial)
open StringPatternPair.PairFlow (Site immediate immediate_iff observation allocation request
  request_iff request_exact)
open Values (Text Datum)

def program (strict checked : Bool) (recv arg : Site) (sites : List Site) : Program → Code Unit
  | .declare name base inv =>
    (input checked recv base).bind fun v =>
      (invoke arg v inv).bind fun x => bindGlobal strict name x
  | .compare base r rs =>
    (input checked recv base).bind fun v =>
      (command arg v r).bind fun _ => more rs sites

def Replay (strict checked : Bool) (recv arg : Site) (sites : List Site) (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program strict checked recv arg sites p) initial)
    (Flow.VM.start (.done ()) t)

def Complete (strict : Bool) (p : Program) :=
  ∃ recv arg sites t, Replay strict false recv arg sites p t

theorem complete_iff {strict p} : Complete strict p ↔ Verified p := by
  constructor
  · rintro ⟨recv,arg,sites,t,trace⟩
    have ran := Flow.VM.execution_iff.mp trace
    cases p with
    | declare =>
      obtain ⟨v,h,start,tail⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨x,u,first,rest⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨ok,rfl⟩ := (bind_effect ..).run.mp rest
      exact .declare (input_iff.mp ⟨recv,start⟩) (invoke_iff.mp ⟨arg,first⟩) (stored_iff.mp ok)
    | compare =>
      obtain ⟨v,h,start,tail⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp tail
      exact .compare (input_iff.mp ⟨recv,start⟩) (command_iff.mp ⟨arg,first⟩)
        (more_iff.mp ⟨sites,rest⟩)
  intro ok
  cases ok with
  | declare start call put =>
    obtain ⟨recv,init⟩ := input_iff.mpr start
    obtain ⟨arg,first⟩ := invoke_iff.mpr call
    exact ⟨recv,arg,[],_,Flow.VM.execution_iff.mpr (.bind init (.bind first
      ((bind_effect ..).run.mpr ⟨stored_iff.mpr put,rfl⟩)))⟩
  | compare start first tail =>
    obtain ⟨recv,init⟩ := input_iff.mpr start
    obtain ⟨arg,ran⟩ := command_iff.mpr first
    obtain ⟨sites,rest⟩ := more_iff.mpr tail
    exact ⟨recv,arg,sites,_,Flow.VM.execution_iff.mpr (.bind init (.bind ran rest))⟩

def layout : Program → List Site
  | .declare .. => []
  | .compare _ _ rs => rs.map fun _ => .allocate

def Trace (strict : Bool) (p : Program) (t : World) :=
  Replay strict true .allocate .allocate (layout p) p t

theorem trace_iff {strict p t} : Trace strict p t ↔ execute p = some t := by
  rw [Trace,Replay,Flow.VM.execution_iff]
  cases p with
  | declare name base x =>
    rw [program,Flow.Runs.bind_iff,execute]
    constructor
    · rintro ⟨v,h,start,tail⟩
      obtain ⟨a,u,call,rest⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨ok,rfl⟩ := (bind_effect ..).run.mp rest
      rw [input_exact.mp start]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [invoke_exact.mp call]
      dsimp only [Option.bind_some]
      rw [ok]
      rfl
    intro ok
    obtain ⟨⟨v,h⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨a,u⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨v,h,input_exact.mpr start,.bind (invoke_exact.mpr call)
      ((bind_effect ..).run.mpr ⟨GeneratorMeta.guarded seen,rfl⟩)⟩
  | compare base r rs =>
    rw [program,Flow.Runs.bind_iff,execute,layout]
    constructor
    · rintro ⟨v,h,start,tail⟩
      obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp tail
      rw [input_exact.mp start]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [command_exact.mp first]
      exact more_exact.mp rest
    intro ok
    obtain ⟨⟨v,h⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,first,tail⟩ := Assign.bind_some_iff.mp rest
    exact ⟨v,h,input_exact.mpr start,.bind (command_exact.mpr first) (more_exact.mpr tail)⟩

theorem check_iff {strict p} : (∃ t, Trace strict p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,ran⟩
    rw [check,trace_iff.mp ran]
    rfl
  intro hit
  cases eq : execute p with
  | none => rw [check,eq] at hit; cases hit
  | some t => exact ⟨t,trace_iff.mpr eq⟩

end JsProof.Test262.StringPatternDirect.DirectFlow

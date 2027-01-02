import FlowClassStringOverrideFile

/-! All method overrides use the exact argument evaluator, including its heap for function arguments. No declaration supplied by a caller enters this run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open StringScripts (World)

theorem patch_iff {k b v f} : patch k b = some (v,f) ↔ Patched k b v f := by
  refine ⟨patched,?_⟩
  rintro ⟨_,read,wrote⟩
  rw [patch]
  exact Assign.bind_some_iff.mpr ⟨(v,initial),StringMutation.read_iff.mpr read,
    Assign.bind_some_iff.mpr ⟨f,StringMember.MemberFlow.stepped_iff.mpr wrote,rfl⟩⟩

theorem restore_iff {k h old t} : restore k h old = some t ↔ Restored k h old t := by
  refine ⟨restored,?_⟩
  rintro ⟨set,o,found,own⟩
  rw [restore]
  refine Assign.bind_some_iff.mpr ⟨t,Strings.Member.write_iff.mpr (.assignment set),
    Assign.bind_some_iff.mpr ⟨o,found,?_⟩⟩
  rw [guard,ite_eq_left own]
  rfl

theorem execute_iff {p w} : execute p = some w ↔ Runs p w := by
  refine ⟨ran,?_⟩
  rintro ⟨old,f,v,t,u,made,applied,wrote,_,inspected⟩
  rw [execute]
  exact Assign.bind_some_iff.mpr ⟨(old,f),patch_iff.mpr made,
    Assign.bind_some_iff.mpr ⟨(.normal v,t),applied.run,
      Assign.bind_some_iff.mpr ⟨u,restore_iff.mpr wrote,StringCreation.inspect_iff.mpr inspected⟩⟩⟩

theorem exact_trace {p w} : Trace p w ↔ execute p = some w :=
  trace_iff.trans execute_iff.symm

theorem unique {p w u} (a : Trace p w) (b : Trace p u) : w = u :=
  Option.some.inj ((exact_trace.mp a).symm.trans (exact_trace.mp b))

theorem check_iff {p} : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  rintro ⟨w,runs⟩
  rw [check,execute_iff.mpr runs]
  rfl

theorem exact_iff {p} : Complete p ↔ check p = true :=
  complete_iff.trans check_iff.symm

theorem checked_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringCreationScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,exact_iff.mpr ok⟩

end JsProof.Test262.StringOverride.OverrideFlow

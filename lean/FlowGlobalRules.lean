import FlowLexicalFacts
import FlowConstructionRun

/-!
Global value properties participate in identifier resolution. A shadowing
binding in its temporal dead zone still hides the intrinsic. A simple
write performs the right operand before it fails, retaining its effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
variable {m : Module} {sys : Machine} {s t : World} {name : String}
  {x v : Val} {e : Expr} {p : Fixed}

theorem Module.global_reference (empty : Env.find name s.frames = none)
    (absent : resolve m name = none) (ordinary : ErrorKind.named name = none)
    (known : immutableGlobal name = some x) :
    reference m s name = some (some x) := by
  rw [reference,empty,absent]
  dsimp only [Option.orElse, Option.map]
  rw [ordinary]
  change (immutableGlobal name).map some = _
  rw [known]
  rfl

theorem Runs.global_value (empty : Env.find name s.frames = none)
    (absent : Module.resolve m name = none) (ordinary : ErrorKind.named name = none)
    (known : immutableGlobal name = some x) :
    Runs sys (eval m (.ident name)) s (.ok x) s :=
  .localValue (Module.lookup_iff.mpr (Module.global_reference empty absent ordinary known))

theorem Runs.global_write (empty : Env.find name s.frames = none)
    (known : immutableGlobal name = some x) (y : Val) :
    Runs sys (Act.assignLocal name y) s (.error .typeError) s := by
  rw [Act.assignLocal,Runs.read_iff,Env.assignment,empty]
  dsimp only
  rw [known]
  exact .done

theorem Runs.global_assign (operand : Runs sys (eval m e) s (.ok v) t)
    (empty : Env.find name t.frames = none) (known : immutableGlobal name = some x) :
    Runs sys (eval m (.assign (.ident name) e)) s (.error .typeError) t := by
  refine Runs.evalOperand (lhs := .ident name) (ref := .localVar name)
    (k := fun ref => assignment m ref (eval m e)) (by rw [evaluate]; rfl) .done ?_
  exact operand.thenDo (Runs.global_write empty known v)

theorem Runs.fixed_reference (absent : Module.reference m s p.base = none) :
    Runs sys (evaluate m (.fixed p)) s (.ok (.ref (.fixed p))) s := by
  rw [evaluate]
  apply Runs.thenDo (a := Reference.fixed p) _ .done
  rw [Instance.fixed,Runs.read_iff,absent]
  exact .done

theorem Runs.fixed_value (absent : Module.reference m s p.base = none) :
    Runs sys (eval m (.fixed p)) s (.ok (Module.fixedValue m p)) s :=
  (Runs.fixed_reference absent).thenDo .done

theorem Runs.fixed_shadow (found : Module.reference m s p.base = some (some v)) :
    Runs sys (evaluate m (.fixed p)) s (.ok (.ref (.member v (keyValue p.property)))) s := by
  rw [evaluate]
  apply Runs.thenDo (a := Reference.member v (keyValue p.property)) _ .done
  rw [Instance.fixed,Runs.read_iff,found]
  exact .done

theorem Runs.fixed_uninitialized (early : Module.reference m s p.base = some none) :
    Runs sys (eval m (.fixed p)) s (.error .referenceError) s := by
  rw [eval,evaluate]
  apply Runs.aborted
  apply Runs.aborted
  rw [Instance.fixed,Runs.read_iff,early]
  exact .done

theorem Runs.fixed_assign (absent : Module.reference m s p.base = none)
    (operand : Runs sys (eval m e) s (.ok v) t) :
    Runs sys (eval m (.assign (.fixed p) e)) s (.error .typeError) t := by
  refine Runs.evalOperand (lhs := .fixed p) (ref := .fixed p)
    (k := fun ref => assignment m ref (eval m e)) (by rw [evaluate]; rfl)
    (Runs.fixed_reference absent) ?_
  exact operand.thenDo .done

theorem Runs.fixed_delete (absent : Module.reference m s p.base = none) :
    Runs sys (eval m (.delete (.fixed p))) s (.error .typeError) s := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact (Runs.fixed_reference absent).thenDo .done

end JsProof.Flow

import FlowConversionMatch
import FlowConstructionRun

/-!
Resolve a conversion candidate before evaluating its arguments. Arguments
run even when a selected intrinsic ignores their values. The intrinsic
can perform a conversion only after the whole list returns normally.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.ConversionCall
variable {sys : Machine} {m : Module} {s u t : World} {x : Val} {r : Reply}
  {op : ConversionCall} {args : List Expr} {vs : List Val} {e : Expr}

theorem expression_iff :
    Runs sys (eval m (.conversionCall op args)) s r t ↔
      Runs sys (conversionCall m op (arguments m args)) s r t := by
  rw [eval,evaluate,Runs.force_value_iff]

theorem intrinsic_iff (free : Module.reference m s op.base = none) :
    Runs sys (eval m (.conversionCall op args)) s r t ↔
      (∃ error, Runs sys (arguments m args) s (.error error) t ∧ r = .error error) ∨
      (∃ values mid, Runs sys (arguments m args) s (.ok values) mid ∧
        Runs sys (invoke m op values) mid r t) := by
  rw [expression_iff,conversionCall,Runs.read_iff,free]
  constructor
  · intro ran
    obtain ⟨first,mid,one,two⟩ := Runs.bind_iff.mp ran
    cases first with
    | error error => cases two; exact .inl ⟨error,one,rfl⟩
    | ok values => exact .inr ⟨values,mid,one,two⟩
  · rintro (⟨_,abrupt,rfl⟩ | ⟨_,_,first,thenRun⟩)
    · exact .aborted abrupt
    · exact first.thenDo thenRun

theorem single (free : Module.reference m s op.base = none)
    (arg : Runs sys (eval m e) s (.ok x) u)
    (after : Runs sys (invoke m op [x]) u r t) :
    Runs sys (eval m (.conversionCall op [e])) s r t := by
  apply (intrinsic_iff free).mpr
  refine .inr ⟨[x],u,?_,after⟩
  rw [arguments]
  exact arg.thenDo .done

theorem uninitialized (tdz : Module.reference m s op.base = some none) :
    Runs sys (eval m (.conversionCall op args)) s r t ↔ r = .error .referenceError ∧ t = s := by
  rw [expression_iff,conversionCall,Runs.read_iff,tdz]
  exact Runs.done_iff.trans (and_congr eq_comm eq_comm)

theorem rebound (bound : Module.reference m s op.base = some (some x)) (plain : op.method = none) :
    Runs sys (eval m (.conversionCall op args)) s r t ↔
      Runs sys (callTarget m (.value x) (arguments m args)) s r t := by
  rw [expression_iff,conversionCall,Runs.read_iff,bound,plain]

theorem rebound_method {key : Key} (bound : Module.reference m s op.base = some (some x))
    (selected : op.method = some key) :
    Runs sys (eval m (.conversionCall op args)) s r t ↔
      Runs sys (callTarget m (.ref (.member x (keyValue key))) (arguments m args)) s r t := by
  rw [expression_iff,conversionCall,Runs.read_iff,bound,selected]

theorem boolean_all (xs : List Val) :
    Runs sys (invoke m .boolean xs) s r t ↔
      r = .ok (flag (truth (xs.headD .undef))) ∧ t = s :=
  Runs.done_iff.trans (and_congr eq_comm eq_comm)

theorem object_tests (i : Nat) (rest : List Val) :
    invoke m .finite (.object i :: rest) = Act.pure (flag false) ∧
    invoke m .nan (.object i :: rest) = Act.pure (flag false) ∧
    invoke m .integer (.object i :: rest) = Act.pure (flag false) ∧
    invoke m .safe (.object i :: rest) = Act.pure (flag false) ∧
    invoke m .boolean (.object i :: rest) = Act.pure (flag true) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem safe_iff (d : Values.Datum) (rest : List Val) :
    Runs sys (invoke m .safe (.primitive d :: rest)) s (.ok (flag true)) t ↔
      (∃ z : Int, Test262.NumberOps.Exact d z ∧ z.natAbs ≤ 2^53 - 1) ∧ s = t := by
  change Runs sys (Act.pure (flag (Test262.NumberOps.isSafeInteger d))) s (.ok (flag true)) t ↔ _
  rw [Act.pure,Runs.done_iff,← Test262.NumberOps.isSafeInteger_iff]
  cases Test262.NumberOps.isSafeInteger d
  · exact ⟨fun h => (by cases h.1),fun h => (by cases h.1)⟩
  · exact ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩

end JsProof.Flow.ConversionCall

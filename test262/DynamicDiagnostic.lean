namespace Case0

def graph : List Modules.File := [GRAPH]

def refusal : DynamicDiagnostic.Kind := KIND

theorem diagnostic : ∀ strict, DynamicDiagnostic.Pass refusal strict graph :=
  DynamicDiagnostic.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicDiagnosticComposition.Pass refusal strict graph :=
  fun strict => DynamicDiagnosticComposition.pass_iff.mpr (diagnostic strict)

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echoGraph Case0.graph

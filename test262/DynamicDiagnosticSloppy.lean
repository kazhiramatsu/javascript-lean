namespace Case0

def graph : List Modules.File := [GRAPH]

def refusal : DynamicDiagnostic.Kind := KIND

theorem diagnostic : DynamicDiagnostic.Pass refusal false graph :=
  DynamicDiagnostic.sound (by kernel_rfl)

theorem composed : DynamicDiagnosticComposition.Pass refusal false graph :=
  DynamicDiagnosticComposition.pass_iff.mpr diagnostic

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echoGraph Case0.graph

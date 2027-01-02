import FlowInput

/-! A draft is intentionally incomplete. The kernel must check both
non-vacuity and behavior before the driver reports a successful proof. -/
def main : IO Unit := do
  IO.println "import FlowInput"
  IO.println ""
  IO.println "open JsProof.Flow"
  IO.println "namespace UserProof"
  IO.println ""
  IO.println "-- Fill in every precondition, postcondition and proof hole."
  IO.println "-- A postcondition sees both the incoming and outgoing heap."
  IO.println "def contracts : Contracts := ["
  let names := FlowInput.program.map JsProof.Flow.Decl.name
  for (name,i) in names.zipIdx do
    let comma := if i + 1 = names.length then "" else ","
    IO.println ("  { name := " ++ reprStr name ++ ",")
    IO.println "    pre := fun _heap _receiver _args => ?_,"
    IO.println ("    post := fun _heap _receiver _args _out _after => ?_ }" ++ comma)
  IO.println "]"
  IO.println ""
  IO.println "theorem checked : Verified FlowInput.program contracts := by"
  IO.println "  -- Pick a request depth for this input or use a proved summary."
  IO.println "  -- Conditions.bounded handles a uniform depth, Conditions.call uses a contract."
  IO.println "  apply Conditions.verified.mp"
  IO.println "  refine ⟨(by intro h; cases h), (by decide +kernel), ?_⟩"
  for name in names do
    IO.println ("  -- " ++ name)
    IO.println "  refine ⟨rfl, ?_, ?_, ?_⟩"
    IO.println "  · exact ?_  -- witness for Contract.live"
    IO.println "  · intro heap receiver args pre"
    IO.println "    exact ?_  -- a sufficient depth and its conditions, for this input"
  IO.println "  trivial"
  IO.println ""
  IO.println "end UserProof"

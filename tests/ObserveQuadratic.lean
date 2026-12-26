import DescentCheck

open JsProof.Descent

private def casesFor (r : Scheme) : List Quadratic :=
  let q := Quadratic.inferred r
  let b := r.base
  let d := (r.stride : Int)
  [q, ⟨-q.square, -q.linear, -q.constant, -q.scale⟩,
   {q with constant := q.constant + 1},
   {q with linear := q.linear + 1, constant := q.constant - b},
   {q with square := q.square + 1, linear := q.linear - 2*b - d,
           constant := q.constant + b*(b+d)},
   ⟨1,1,0,2⟩, ⟨0,1,0,1⟩, ⟨0,0,0,0⟩, ⟨0,0,1,0⟩]

private def render (row : Quadratic.Decision) : String :=
  match row with
  | .proved => "proved"
  | .unsupported => "unsupported"
  | .refuted w => String.intercalate "," ["refuted", toString w.depth, toString w.input,
      toString w.actual, toString w.steps, toString w.lhs, toString w.rhs]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let source ← input.getLine
    if source.isEmpty then break
    let .ok decl := Source.parseOne source | throw (IO.userError "invalid generated module")
    for q in casesFor decl.scheme do
      let .ok decision := Source.checkQuadratic source q | throw (IO.userError "source check failed")
      IO.println (String.intercalate "," [toString q.square, toString q.linear, toString q.constant,
        toString q.scale, render decision])

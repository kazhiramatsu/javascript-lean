import DescentSource

-- Finite comparison with Node. The all-input theorem is in Descent.lean.
open JsProof.Descent

private def outcome : Attempt → String
  | .done (.big n) => toString n
  | .exhausted => "exhausted"
  | _ => "unexpected"

private def observations (r : Scheme) : IO String := do
  let mut misses := 0
  let bad := if r.stride = 1 then [r.base - 1] else [r.base - 1, r.base + 1]
  for n in bad do
    let .exhausted := run r.body 257 (start r.body n)
      | throw (IO.userError "unexpected finite exit")
    misses := misses + 1
  let mut row := toString misses
  for k in [0:25] do
    let n := r.input k
    let t := cost k
    let before := outcome (run r.body (t-1) (start r.body n))
    let actual := outcome (run r.body t (start r.body n))
    let after := outcome (run r.body (t+5) (start r.body n))
    row := row ++ "|" ++ String.intercalate "," [toString n, actual, toString t, before, after]
  return row

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let .ok d := Source.parseOne line | throw (IO.userError s!"parser rejected {line}")
    IO.println (← observations d.scheme)

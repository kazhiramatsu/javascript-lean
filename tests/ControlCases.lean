import ValueSource
import ValueModel

/- Each fixture is static. Step tags accompany successful transitions.
   Neither this trace nor the Node oracle is imported by the model. -/
set_option backward.match.sparseCases false
open JsProof.Values

private def encode : Datum → String
  | .undef => "undefined"
  | .null => "null"
  | .flag b => toString b
  | .big z => toString z ++ "n"
  | .number n => "num:" ++ toString n.bits.toNat
  | .text s => "text:" ++ String.intercalate "," (s.map toString)

private def outcome : Output Datum → String
  | .ret v _ _ => encode v
  | .typeError => "throw:TypeError"
  | .prototype .length => "prototype:length"
  | .prototype (.index i) => "prototype:" ++ toString i

private def tag : State Atom Datum → String
  | .visit (.leaf _) _ => "leaf"
  | .visit (.neg _) _ => "neg"
  | .visit (.bin ..) _ => "bin"
  | .visit (.cond ..) _ => "cond"
  | .resume _ (.neg :: _) => "invert"
  | .resume v (.logical op _ :: _) => if op.takesRight v then "take" else "skip"
  | .resume v (.branch .. :: _) => match v.test with
    | some true => "yes"
    | some false => "no"
    | none => "abrupt"
  | .resume _ [] => "halt"

private def trace (sem : Interpreter Atom Datum) :
    Nat → State Atom Datum → List String → Option (Output Datum × List String)
  | 0, st, rules => (finish st).map fun o => (o, rules.reverse)
  | n+1, st, rules => match tick sem st with
    | none => (finish st).map fun o => (o, rules.reverse)
    | some next => trace sem n next (tag st :: rules)

private def inputs : List Datum :=
  [.undef, .null, .flag false, .flag true, .big 0, .big 1, .big (-7),
   .big 9007199254740993, .number .nan, .number Number.posZero,
   .number Number.negZero, .number Number.posInfinity, .number Number.negInfinity,
   .number (Number.ofNat 1), .number (Number.ofInt (-2)), .number (Number.ofBits 1),
   .number (Number.ofBits 0x7fefffffffffffff), .text [], .text [0], .text [48],
   .text [0xD83D], .text [0xDE00], .text [0xD83D, 0xDE00], .text [101,769],
   .text [49,50,51,52,53,54,55], .text [49,50,51,52,53,54,55,56],
   .text (List.replicate 40 65)]

def main : IO Unit := do
  let .ok decls := Source.parseAll (include_str "controls.mjs")
    | throw (IO.userError "invalid control fixture")
  for d in decls do
    unless d.body.all Atom.supported do throw (IO.userError d.name)
    for x in inputs do
      let some (v, rules) := trace (concrete x) d.body.bound (.visit d.body []) []
        | throw (IO.userError s!"no result for {d.name}")
      let projected := ((symbolic x.shape).eval d.body).map (Projection.apply x)
      unless decide (v = projected) do throw (IO.userError s!"wrong projection for {d.name}")
      IO.println (String.intercalate "\t" [d.name, encode x, outcome v, String.intercalate "," rules])

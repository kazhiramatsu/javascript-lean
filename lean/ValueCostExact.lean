import ValueCost
import ValueModel

/- Cost and exhaustion are completely determined by the symbolic shape
   on the supported fragment. The output retains the actual payload. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

theorem cost_exact (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true) :
    (concrete x).cost e = (symbolic x.shape).cost e :=
  Interpreter.map_cost (Projection.apply x) (s := symbolic x.shape) (t := concrete x)
    (read_exact x) rfl ok

theorem drive_exact (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true) (n : Nat) :
    drive (concrete x) n (.visit e []) =
      (drive (symbolic x.shape) n (.visit e [])).map (Output.map (Projection.apply x)) :=
  Interpreter.map_drive (Projection.apply x) (s := symbolic x.shape) (t := concrete x)
    (read_exact x) rfl ok n

theorem cost_same_shape {x y : Datum} (same : x.shape = y.shape)
    {e : Tree Atom} (ok : e.all Atom.supported = true) :
    (concrete x).cost e = (concrete y).cost e := by
  rw [cost_exact x ok, cost_exact y ok, same]

theorem drive_symbolic_iff (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true)
    {n : Nat} {out : Output Datum} :
    drive (concrete x) n (.visit e []) = some out ↔
      (symbolic x.shape).cost e ≤ n ∧
      ((symbolic x.shape).eval e).map (Projection.apply x) = out := by
  rw [drive_cost_iff, cost_exact x ok, eval_exact x ok]

end JsProof.Values

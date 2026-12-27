import Test262Reflexivity
import Lean.Elab.Term

def echo (source : String) : IO Unit :=
  IO.println ("source " ++ (Lean.Json.str source).compress)

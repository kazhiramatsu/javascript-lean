import FlowAssignExprCore
import ObjectCompoundBinary

/-!
Each operand is converted after RHS evaluation, left to right. Addition
defers its numeric branch until both default-hint conversions complete.
A thrown conversion returns immediately with the heap at that point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.AssignExpr
open Objects
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectEffect (Code next lift chain atomic)
open Effect (Implements)

variable {S Q R L Ref : Type} {sys : System (Heap S) Q R}
  {a : Actions S L Ref} {m : Arithmetic S}
  {op : Operator} {b : Binary} {x y : Objects.Value}
  {h t : Heap S} {result : Objects.Completion Objects.Value}

def convert (m : Arithmetic S) (b : Binary) (v : Objects.Value) :
    Code S Q R Objects.Value :=
  next (lift fun h => Conversion.Exotic.run m.conversion m.symbol h b.hint v) fun primitive =>
    lift fun t => Compound.afterPrimitive m b t primitive

def calculate (m : Arithmetic S) (b : Binary) (x y : Objects.Value) :
    Code S Q R Objects.Value :=
  next (convert m b x) fun left =>
    next (convert m b y) fun right =>
      lift fun t => (m.compute b left right).map fun v => (v,t)

theorem converted :
    Implements sys (convert m b x) (fun h => Compound.convert m b h x) := by
  unfold convert Compound.convert
  apply chain (atomic _)
  intro _
  exact atomic _

theorem calculated :
    Implements sys (calculate m b x y) (fun h => Compound.calculate m b h x y) := by
  unfold calculate Compound.calculate
  apply chain converted
  intro _
  apply chain converted
  intro _
  exact atomic _

theorem conversion_iff : Runs sys (convert m b x) h result t ↔
    Compound.Converted m b h x (result,t) :=
  converted.trans Compound.convert_iff

theorem calculation_iff : Runs sys (calculate m b x y) h result t ↔
    Compound.Calculated m b h x y (result,t) :=
  calculated.trans Compound.calculate_iff

def usingArithmetic (a : Actions S L Ref) (m : Arithmetic S) : Parts S Q R L Ref :=
  { parts a with apply := calculate m }

theorem arithmetic_parts
    (agree : ∀ h b x y, a.apply h b x y = Compound.calculate m b h x y) :
    Matches sys a (usingArithmetic a m) := by
  refine ⟨atomic _,fun _ => atomic _,fun _ => atomic _,?_,fun _ _ => atomic _⟩
  intro b x y h v t
  dsimp only
  rw [agree]
  exact calculated

theorem operation_iff
    (agree : ∀ h b x y, a.apply h b x y = Compound.calculate m b h x y) :
    Runs sys (compile a (usingArithmetic a m) op) h result t ↔
      Compound.Executes a op h (result,t) :=
  compile_iff (arithmetic_parts agree)

end JsProof.Flow.AssignExpr

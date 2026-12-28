import Test262VariableHoistReadback
import Test262GeneratorMetaEval
import Test262PropertyHelper

/-!
An ordinary global object with no global lexical binding. Identifier references and computed this-property references resolve independently to the same own data slot. A repeated var creates no extra binding or assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open Objects
open GeneratorMeta (ascii key unpack repack)
open VariableHoist (binding_iff allocate)

inductive Reference where
  | name (x : String)
  | field (s : Values.Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Reference.target : Reference → Key
  | .name x => key x
  | .field s => .string s

def global (x : String) := allocate false [key x]

def store (x : String) (v : Objects.Value) :=
  (global x).put (key x) (.data v true true false)

def value (g : Object) (r : Reference) : Option Objects.Value :=
  match g.own r.target with
  | some (.data v _ _ _) => some v
  | _ => none

def write (g : Object) (r : Reference) (v : Objects.Value) :=
  LexicalDynamic.put g r.target v

def world (g : Object) : Heap Unit := ⟨[g],()⟩

def erase (g : Object) (r : Reference) := Test262.Properties.delete (world g) 0 r.target

theorem same_target (x) : (Reference.name x).target = (Reference.field (ascii x)).target := rfl

theorem identical (g : Object) (x v) :
    value g (.name x) = value g (.field (ascii x)) ∧
    write g (.name x) v = write g (.field (ascii x)) v ∧
    erase g (.name x) = erase g (.field (ascii x)) :=
  ⟨rfl,rfl,rfl⟩

theorem descriptor (x : String) : (global x).own (key x) = some (.data .undef true true false) :=
  binding_iff.mpr (.head _)

theorem descriptor_after (x : String) (v : Objects.Value) :
    (store x v).own (key x) = some (.data v true true false) :=
  Object.own_put ..

theorem writes (x v) : write (global x) (.field (ascii x)) v = some (store x v) := by
  change LexicalDynamic.put (global x) (key x) v = _
  rw [LexicalDynamic.put,descriptor]
  rfl

theorem reads (x v) :
    value (store x v) (.name x) = some v ∧
    value (store x v) (.field (ascii x)) = some v := by
  have hit : value (store x v) (.name x) = some v := by
    rw [value,Reference.target,descriptor_after]
  exact ⟨hit,hit⟩

theorem nonconfigurable {g : Object} {x v}
    (hit : g.own (key x) = some (.data v true true false)) :
    erase g (.name x) = some (.normal false,world g) ∧
    erase g (.field (ascii x)) = some (.normal false,world g) := by
  have denied : erase g (.name x) = some (.normal false,world g) := by
    have node : (world g).node 0 = some g := rfl
    simp only [erase,Reference.target,Test262.Properties.delete,node,hit]
    rfl
  exact ⟨denied,denied⟩

theorem duplicate (x) :
    allocate false [key x,key x] = global x := by
  have unchanged : VariableHoist.reserve false (global x) (key x) = global x := by
    rw [VariableHoist.reserve,descriptor]; rfl
  exact unchanged

theorem roundtrip (x v) :
    write (global x) (.name x) v = some (store x v) ∧
    erase (global x) (.name x) = some (.normal false,world (global x)) ∧
    erase (store x v) (.field (ascii x)) = some (.normal false,world (store x v)) ∧
    value (store x v) (.name x) = some v :=
  ⟨writes x v,(nonconfigurable (descriptor x)).1,
    (nonconfigurable (descriptor_after x v)).2,(reads x v).1⟩

end JsProof.Test262.VariableGlobal

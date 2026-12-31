import Test262FunctionNameAssignmentBindings

/-! The dynamic identifier is resolved by a with binding. The object projection keeps its prototype link and missing @@unscopables lookup. Other property destinations are ordinary own writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

open Objects.Compound.Env (Record Context Resolves resolve write)
open FunctionSurface (Store)

def dynamic := key "dynamic"
def data (k : Key) (v : V) : Key × Descriptor := (k,.data v true true true)

def scope : Context Unit :=
  { name := ascii "dynamic", strict := false, unscopables := 0
    calls := FunctionNameFor.noGetter
    load := fun _ _ => none
    store := fun _ _ _ => none
    referenceError := fun h => (.undef,h) }

def environment : List Record := [.object 2 true,.frame 0]
def holder (props : List (Key × Descriptor)) : Store :=
  ⟨[{}, {}, {prototype := some 0,properties := props}],()⟩

def loaded (v : V) := holder [data dynamic v]
def Visible (v : V) :=
  Resolves scope (loaded (.primitive .null)) environment (.normal (some (.object 2 true)),loaded (.primitive .null)) ∧
  write scope (loaded (.primitive .null)) (.object 2 true) v = some (.normal (),loaded v) ∧
  Get FunctionNameFor.noGetter (loaded v) 2 dynamic (.object 2) 1 (.normal v,loaded v)

theorem visible (v : V) : Visible v := by
  exact ⟨Objects.Compound.Env.resolve_iff.mp rfl,rfl,get_iff.mpr rfl⟩

def member (name : String) (props : List (Key × Descriptor)) (value : V) :=
  let after := holder (props ++ [data (key name) value])
  Set FunctionNameFor.noGetter (holder props) 2 (key name) value (.object 2) 3
    (.normal true,after) ∧
  Get FunctionNameFor.noGetter after 2 (key name) (.object 2) 1 (.normal value,after)

theorem own (old value : V) :
    member "prop" [] old ∧ member "literal" [data (key "prop") old] value :=
  ⟨⟨set_iff.mpr rfl,get_iff.mpr rfl⟩,⟨set_iff.mpr rfl,get_iff.mpr rfl⟩⟩

end JsProof.Test262.FunctionNameAssignment

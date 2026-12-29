import Test262EvalBuiltinFault

/-!
The global bindings x and result are real properties of fresh ordinary objects. The propertyHelper probe retains the stored original value across the failed write. Enumeration over the projection never invokes the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

def declaration (variableName : String) : Object :=
  ({} : Object).put (key variableName) (.data .undef true true false)

def scopeHeap (variableName : String) := (initial.allocate (declaration variableName)).2

def saved (variableName : String) (v : V) :=
  (scopeHeap variableName).setNode 7 ((declaration variableName).put (key variableName)
    (.data v true true false))

def Saved (variableName : String) (v : V) (call : Calls Unit) :=
  let h := scopeHeap variableName
  let t := saved variableName v
  initial.node 7 = none ∧
    Set call h 7 (key variableName) v (.object 7) 1 (.normal true,t) ∧
    Get call t 7 (key variableName) (.object 7) 1 (.normal v,t)

theorem var_saved (call : Calls Unit) (name : String) (v : V) : Saved name v call := by
  have found : (scopeHeap name).node 7 = some (declaration name) := rfl
  have slot : (declaration name).own (key name) = some (.data .undef true true false) :=
    Object.own_put _ _ _
  have changed := Heap.node_setNode found ((declaration name).put (key name) (.data v true true false))
  exact ⟨rfl,⟨_,.own found slot,.data (.replace found slot)⟩,
    ⟨_,.own changed (Object.own_put _ _ _),.data⟩⟩

def Probed (call : Calls Unit) :=
  let first := scopeHeap "x"
  let last := saved "x" (num 1)
  Get call first evalId lengthKey (.object evalId) 1 (.normal (num 1),first) ∧
  Saved "x" (num 1) call ∧
  Properties.WriteProbe call last evalId lengthKey (num 1) trial false last ∧
  Get call last evalId lengthKey (.object evalId) 1 (.normal (num 1),last)

theorem probed (call : Calls Unit) : Probed call := by
  have first : (scopeHeap "x").node evalId = some builtin := rfl
  have last : (saved "x" (num 1)).node evalId = some builtin := rfl
  have entry := realm.2.2.1
  have read : Get call (saved "x" (num 1)) evalId lengthKey (.object evalId) 1
      (.normal (num 1),saved "x" (num 1)) := ⟨_,.own last entry,.data⟩
  exact ⟨⟨_,.own first entry,.data⟩,var_saved _ _ _,
    ⟨_,num 1,⟨_,.own last entry,.readonly⟩,read,rfl,.inr ⟨rfl,rfl⟩⟩,read⟩

def success : V := .primitive (.flag true)

def EnumerableCheck (call : Calls Unit) :=
  let last := saved "result" success
  builtin.own lengthKey = some lengthDescriptor ∧ lengthDescriptor.enumerable = false ∧
  Saved "result" success call ∧
    (∀ body : ForIn.Body Unit, ForIn.Walk body last (ForIn.start evalId) [] last) ∧
    Get call last 7 (key "result") (.object 7) 1 (.normal success,last)

theorem enumerable (call : Calls Unit) : EnumerableCheck call := by
  have v := var_saved call "result" success
  refine ⟨realm.2.2.1,rfl,v,?_,v.2.2⟩
  intro body
  have run : ForIn.run ForIn.still 8 (saved "result" success) (ForIn.start evalId) =
      some ([],saved "result" success) := rfl
  apply no_iteration body ⟨[],run⟩
  intro name seen
  cases ((ForIn.sound run).exact evalId).2.2 name |>.mpr seen

end JsProof.Test262.EvalBuiltin

import Test262StringSplitInputsValues

/-! Var declarations target a fresh global object. Undefined is
a read-only binding, shared by the separator and limit expressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)

def global := StringSplit.initial.nodes.length
def env := proto 0 [(key "undefined",.data .undef false false false)]
def initial := (StringSplit.initial.allocate env).2
def undefinedRef : Lookup := ⟨global,key "undefined",.undef⟩
def subjectRef (p : Program) : Lookup := ⟨global,key p.name,text p.subject⟩

theorem permanent :
    initial.node global = some env ∧ undefinedRef.Read initial :=
  ⟨StringSplit.initial.node_allocate env,Lookup.read rfl⟩

def start (p : Program) : Option World := do
  let t ← GlobalVar.introduce global initial (key p.name)
  GlobalVar.place global t (key p.name) (text p.subject)

def Started (p : Program) (h : World) :=
  ∃ t, ∀ strict, GlobalVar.Introduced global strict initial (key p.name) t ∧
    GlobalVar.Placed global getter strict t (key p.name) (text p.subject) h

theorem started (ok : start p = some h) : Started p h := by
  obtain ⟨t,declared,placed⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,fun strict => ⟨GlobalVar.introduced declared strict,GlobalVar.placed _ placed strict⟩⟩

def reads (p : Program) : Term → List Lookup
  | .self => [subjectRef p]
  | .literal _ => []

def arguments (p : Program) (row : Row) : List Lookup :=
  (match row.separator with | none => [undefinedRef] | some value => reads p value) ++
  (match row.bound with | none => [undefinedRef] | some _ => [])

def expectedRefs (p : Program) : List Term → List Lookup
  | [] => []
  | x::xs => reads p x ++ expectedRefs p xs

end JsProof.Test262.StringSplitInputs

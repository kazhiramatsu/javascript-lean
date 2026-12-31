import Test262FunctionBuiltinConstructSurface

/-! Each member of the real constructor array contributes two calls.
Read the constructor's prototype through its own immutable link, before
visiting the names on that object. No lookup of a skipped key occurs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

def Ready (r : Realm) (s : Owner) := ∃ o xs, Initial r s o xs
def Survey (r : Realm) (s : Owner) := ∃ o xs, Initial r s o xs ∧ Checked r s o xs

theorem surveyed (ready : Ready r owner) : Survey r owner := by
  obtain ⟨o,xs,init⟩ := ready
  exact ⟨o,xs,init,checks init⟩

def Linked (r : Realm) (t : Tag) :=
  ∃ c, r.heap.node (r.owner (.constructor t)) = some c ∧
    c.own FunctionBuiltinPrototype.link =
      some (.data (.object (r.owner (.prototype t))) false false false)

def Reached (r : Realm) (t : Tag) :=
  Get r.call r.heap (r.owner (.constructor t)) FunctionBuiltinPrototype.link
    (.object (r.owner (.constructor t))) 1 (.normal (.object (r.owner (.prototype t))),r.heap)

theorem reached (connected : Linked r t) : Reached r t := by
  obtain ⟨_,root,desc⟩ := connected
  exact ⟨_,.own root desc,.data⟩

structure Fresh (r : Realm) : Prop where
  json : Ready r .json
  math : Ready r .math
  proxy : Ready r .proxy
  pair : ∀ t ∈ constructors, Ready r (.constructor t) ∧ Linked r t ∧ Ready r (.prototype t)

def AllChecks (r : Realm) :=
  Reached r .function ∧ Raises r.node ⟨"Function",["prototype"]⟩ functionPrototype ∧
  Survey r .json ∧ Survey r .math ∧ Survey r .proxy ∧
  Visits constructors (fun t =>
    Survey r (.constructor t) ∧ Reached r t ∧ Survey r (.prototype t)) ∧
  Visits globals (fun m => FunctionBuiltinPrototype.Intrinsic m ∧ Raises r.node (origin m) m)

theorem complete (ready : Fresh r) : AllChecks r := by
  have link := (ready.pair .function (.tail _ (.head _))).2.1
  refine ⟨reached link,raises (prototype_known _),surveyed ready.json,surveyed ready.math,
    surveyed ready.proxy,visits (by decide) ?_,globals_rejected _⟩
  intro t hit
  obtain ⟨a,b,c⟩ := ready.pair _ hit
  exact ⟨surveyed a,reached b,surveyed c⟩

def groups := ["JSON","Math","Proxy"] ++ constructors.map Tag.name

def node25Count :=
  let rows := groups.map fun name =>
    if name = "Math" then (standard "Math").length else (catalog true name).length
  1 + rows.sum + globals.length

theorem inventory_size : groups.length = 18 ∧ node25Count = 255 := ⟨rfl,rfl⟩

end JsProof.Test262.FunctionBuiltinConstruct

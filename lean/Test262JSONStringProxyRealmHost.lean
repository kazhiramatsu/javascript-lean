import Test262JSONStringProxy

/-! A freshly created second realm. Only the intrinsic references
observed by the script are retained. Ownership of the active JSON
builtin and the realm of the proxy constructor are distinct. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxyRealm
open Objects
open JSONStringRealm (State)
open GeneratorMeta (key)

inductive Role where
  | global | json | stringify | proxy | revocable | typeError | errorProto

def offset : Role → Nat
  | .global => 0
  | .json => 1
  | .stringify => 2
  | .proxy => 3
  | .revocable => 4
  | .typeError => 5
  | .errorProto => 6

def loc (remote : Bool) (r : Role) : ObjectId := (if remote then 9 else 2) + offset r

theorem separated (r : Role) : loc false r ≠ loc true r := by cases r <;> decide

theorem same {a b} (r : Role) (eq : loc a r = loc b r) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (separated r eq)
  · exact False.elim (separated r eq.symm)
  · rfl

def prop (remote : Bool) (r : Role) := Descriptor.data (.object (loc remote r)) true false true

def contents (remote : Bool) : Role → Object
  | .global => {properties := [(key "JSON",prop remote .json),
      (key "Proxy",prop remote .proxy),(key "TypeError",prop remote .typeError)]}
  | .json => {properties := [(key "stringify",prop remote .stringify)]}
  | .proxy => {properties := [(key "revocable",prop remote .revocable)]}
  | .typeError => {properties := [(key "prototype",
      .data (.object (loc remote .errorProto)) false false false)]}
  | .errorProto => {properties := [(key "constructor",prop remote .typeError)]}
  | .stringify | .revocable => {}

def block (remote : Bool) := [Role.global,.json,.stringify,.proxy,.revocable,.typeError,
  .errorProto].map (contents remote)

def host : State :=
  {JSONStringRealm.initial with nodes := JSONStringRealm.initial.nodes ++ block false ++ block true ++
    [{properties := [(key "global",.fresh (.object (loc true .global)))]}]}

def start : JSONStringProxy.World := ⟨host,[]⟩

def Reads (h : State) (i : ObjectId) (name : String) (v : ObjectId) :=
  ∀ call, Get call h i (key name) (.object i) 1 (.normal (.object v),h)

theorem fetch :
    Reads host 16 "global" (loc true .global) ∧
    Reads host (loc true .global) "Proxy" (loc true .proxy) ∧
    Reads host (loc true .proxy) "revocable" (loc true .revocable) := by
  refine ⟨?_,?_,?_⟩ <;> intro call <;> exact get_iff.mpr rfl

def owner (i : ObjectId) : Option Bool :=
  if i = loc false .stringify then some false
  else if i = loc true .stringify then some true else none

theorem active (r : Bool) : owner (loc r .stringify) = some r := by cases r <;> rfl

def checkGlobal (h : State) (r : Bool) :=
  decide (h.node (loc r .global) = some (contents r .global))

def checkEntry (h : State) (r : Bool) :=
  checkGlobal h r && decide (h.node (loc r .json) = some (contents r .json))

def Entry (h : State) (r : Bool) :=
  Reads h (loc r .global) "JSON" (loc r .json) ∧
  Reads h (loc r .json) "stringify" (loc r .stringify) ∧
  owner (loc r .stringify) = some r

theorem expectedCtor {h r} (ok : checkGlobal h r = true) :
    Reads h (loc r .global) "TypeError" (loc r .typeError) := by
  intro call
  exact ⟨_,.own (of_decide_eq_true ok)
    (show (contents r .global).own (key "TypeError") = some (prop r .typeError) from rfl),.data⟩

theorem entry {h r} (ok : checkEntry h r = true) : Entry h r := by
  rw [checkEntry,Bool.and_eq_true] at ok
  refine ⟨fun _ => ?_,fun _ => ?_,active r⟩
  · exact ⟨_,.own (of_decide_eq_true ok.1)
      (show (contents r .global).own (key "JSON") = some (prop r .json) from rfl),.data⟩
  · exact ⟨_,.own (of_decide_eq_true ok.2)
      (show (contents r .json).own (key "stringify") = some (prop r .stringify) from rfl),.data⟩

def exception (r : Bool) : Object := {prototype := some (loc r .errorProto)}

def Constructor (h : State) (i : ObjectId) (r : Bool) :=
  ∀ call, Get call h i (key "constructor") (.object i) 2
    (.normal (.object (loc r .typeError)),h)

theorem unique {h i r s} (a : Constructor h i r) (b : Constructor h i s) : r = s := by
  have eq := (a JSONReviver.noGetters).deterministic (b JSONReviver.noGetters)
  exact same .typeError (Objects.Value.object.inj
    (Objects.Completion.normal.inj (congrArg Prod.fst eq)))

def intact (h : State) (r : Bool) :=
  decide (h.node (loc r .typeError) = some (contents r .typeError)) &&
  decide (h.node (loc r .errorProto) = some (contents r .errorProto))

structure Built (h : State) (r : Bool) (i : ObjectId) (t : State) : Prop where
  native : Reads h (loc r .typeError) "prototype" (loc r .errorProto)
  allocation : h.allocate (exception r) = (i,t)
  fresh : h.node i = none
  node : t.node i = some (exception r)
  constructor : Constructor t i r

theorem built {h r} (ok : intact h r = true) :
    Built h r (h.allocate (exception r)).1 (h.allocate (exception r)).2 := by
  rw [intact,Bool.and_eq_true] at ok
  refine ⟨fun _ => ?_,rfl,h.allocate_fresh _,h.node_allocate _,fun _ => ?_⟩
  · exact ⟨_,.own (of_decide_eq_true ok.1)
      (show (contents r .typeError).own (key "prototype") =
        some (.data (.object (loc r .errorProto)) false false false) from rfl),.data⟩
  · exact ⟨_,.parent (h.node_allocate (exception r)) rfl rfl
      (.own (Heap.allocate_preserves (of_decide_eq_true ok.2) _)
        (show (contents r .errorProto).own (key "constructor") = some (prop r .typeError)
          from rfl)),.data⟩

end JsProof.Test262.JSONStringProxyRealm

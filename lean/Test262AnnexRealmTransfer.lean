import Test262AnnexRealmEnv

/-!
A direct eval at Script scope enters a block and creates its ordinary function in both modes. Sloppy eval publishes an extra configurable global alias. Strict eval has its own VariableEnvironment. Host evalScript performs GlobalDeclarationInstantiation in the same Realm using a new Script, with a separate lexical binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexRealm
open GeneratorMeta (num key str repack unpack)
open AnnexEval (V)
open LexicalInit (Store reserve install initialized)

def initial : Env := ⟨AnnexOverwrite.realm.globals,[]⟩
def created := AnnexOverwrite.realm.functions.ordinary "test262Fn"
def functionValue : V := .object created.1

/-- The copied value is obtained from the block's initialized lexical
binding. The lexical record is no longer active after the block. -/
def block : Option V := do
  let cells ← install blockSite functionValue (reserve blockSite false [])
  let some ⟨_,.initialized value⟩ := LexicalInit.lookup blockSite cells | none
  pure value

def setup (strict : Bool) : Option Env := do
  let g ← if strict then some initial.visible else LexicalDynamic.declare initial.visible name true
  let v ← block
  let out ← if strict then some g else AnnexEval.overwrite g "test262Fn" v
  pure ⟨out,[]⟩

def prior (strict : Bool) :=
  if strict then initial else {initial with visible := initial.visible.put name (.fresh functionValue)}

theorem ordinary :
    block = some functionValue ∧ (created.2.role created.1).callable = true ∧
    ∃ o, created.2.heap.node created.1 = some o ∧
      o.own (key "name") = some (.data (str "test262Fn") false false true) ∧
      o.prototype = some GeneratorMeta.functionProto :=
  ⟨rfl,rfl,_,rfl,rfl,rfl⟩

theorem first (strict) : setup strict = some (prior strict) ∧
    (prior strict).visible.own name = (if strict then none else some (.fresh functionValue)) ∧
    resolve (prior strict) = some (if strict then .missing else .found functionValue) ∧
    canDeclare (prior strict) = true :=
  by cases strict <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- evalScript accepts a complete new Script body. Its top-level
lexical declaration remains alive when the host returns undefined. -/
def hostScript (s : Env) (v : V) : Option (V × Env) := do
  let .ok t ← evaluate s v | none
  pure (.undef,t)

theorem host_iff {s v result} :
    hostScript s v = some result ↔ canDeclare s = true ∧ result = (.undef,boundGlobal s v) := by
  rw [hostScript,execute]
  cases canDeclare s with
  | false =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨eq,_⟩; cases eq
  | true =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

def run (strict : Bool) (v : V) : Option (V × Env) := do
  let s ← setup strict
  let (_,t) ← hostScript s v
  let .found x ← resolve t | none
  pure (x,t)

theorem transferred (strict) (v) :
    run strict v = some (v,boundGlobal (prior strict) v) := by
  obtain ⟨setupDone,_,_,admit⟩ := first strict
  exact repack setupDone (repack (host_iff.mpr ⟨admit,rfl⟩) (repack (shadowed ..).1 rfl))

structure Transfer (strict : Bool) (v : V) : Prop where
  direct : setup strict = some (prior strict)
  before : resolve (prior strict) = some (if strict then .missing else .found functionValue)
  script : hostScript (prior strict) v = some (.undef,boundGlobal (prior strict) v)
  tdz : resolve (reserveGlobal (prior strict)) = some .beforeInit
  resumed : resolve (boundGlobal (prior strict) v) = some (.found v)
  own : (boundGlobal (prior strict) v).visible.own name =
    (if strict then none else some (.fresh functionValue))
  once : ∀ w, evaluate (boundGlobal (prior strict) v) w = some .syntax

theorem transfer (strict v) : Transfer strict v := by
  obtain ⟨init,own,old,clear⟩ := first strict
  refine ⟨init,old,host_iff.mpr ⟨clear,rfl⟩,reserved _,(shadowed ..).1,own,?_⟩
  intro w
  rw [execute,(shadowed ..).2.2]
  rfl

end JsProof.Test262.AnnexRealm

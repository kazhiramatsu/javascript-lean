import Test262AccessorBuiltinProbe

/-!
Nullish bases fail while obtaining the method. Neither call enters its body. Each throw materializes a fresh TypeError in the same realm and the catch checks the actual prototype via ordinary instanceof. A missing model result cannot enter the catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)
open Values (Number)

inductive NilBase where
  | undef | null
  deriving Lean.ToExpr, DecidableEq

def NilBase.value : NilBase → V
  | .undef => .undef
  | .null => .primitive .null

def NilBase.read (h : World) : NilBase → Option V
  | .undef => ObjectBox.lookup h "undefined"
  | .null => some (.primitive .null)

def nameKey (computed : Bool) : Key :=
  if computed then .string (ascii "toString") else key "toString"

def failure (h : World) := h.allocate {prototype := some errorProto}

def handler (h : World) (i : ObjectId) : Option Bool := do
  let .object ctor ← ObjectBox.lookup h "TypeError" | none
  guard (ctor = errorCtor)
  let .object proto ← ObjectBox.read h ctor (key "prototype") | none
  Objects.Lineage.contains h i proto

def attempt (h : World) (k : NilBase) (computed : Bool) : Option World := do
  let v ← k.read h
  let (.typeError,t) ← Objects.Invocation.invoke ops h v (nameKey computed) [] | none
  let (i,t) := failure t
  let .true ← handler t i | none
  pure t

theorem interrupted (h : World) (k : NilBase) (computed : Bool) :
    Objects.Invocation.Invoked ops h k.value (nameKey computed) [] (.typeError,h) ∧
    ∀ base t, Objects.Lineage.coerce ObjectBox.realm h k.value ≠ some (.normal base,t) := by
  cases k
  · exact ⟨.failed (.nullish (.inl rfl)),fun _ _ eq => by cases eq⟩
  · exact ⟨.failed (.nullish (.inr rfl)),fun _ _ eq => by cases eq⟩

def once := (failure realm).2
def twice := (failure once).2

theorem caught (k : NilBase) :
    k.read realm = some k.value ∧
    attempt realm k false = some once ∧ handler once realm.nodes.length = some true ∧
    k.read once = some k.value ∧
    attempt once k true = some twice ∧ handler twice once.nodes.length = some true ∧
    realm.nodes.length ≠ once.nodes.length := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

inductive Program where
  | ordinary (first : Probe) (rest : List Probe)
  | caught (base : NilBase)
  deriving Lean.ToExpr, DecidableEq

def run : Program → Option World
  | .ordinary p ps => steps (p::ps) realm
  | .caught k => do attempt (← attempt realm k false) k true

def Runs : Program → World → Prop
  | .ordinary p ps,t => Steps (p::ps) realm t
  | .caught k,t =>
    Objects.Invocation.Invoked ops realm k.value (nameKey false) [] (.typeError,realm) ∧
    attempt realm k false = some once ∧
    Objects.Invocation.Invoked ops once k.value (nameKey true) [] (.typeError,once) ∧
    attempt once k true = some t ∧ t = twice

theorem run_iff : run p = some t ↔ Runs p t := by
  cases p with
  | ordinary p ps => exact steps_iff
  | caught k =>
    obtain ⟨_,one,_,_,two,_,_⟩ := caught k
    have done : run (.caught k) = some twice := repack one two
    constructor
    · intro ok
      cases Option.some.inj (ok.symm.trans done)
      exact ⟨(interrupted ..).1,one,(interrupted ..).1,two,rfl⟩
    · rintro ⟨_,_,_,_,rfl⟩
      exact done

end JsProof.Test262.AccessorBuiltin

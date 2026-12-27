import Test262AsyncConstructCreate

/-!
A fixed harness lookup evaluates (async function* () {}).constructor.
The isConstructor probe uses a fresh ordinary target and the supplied
newTarget. Keep that allocation when constructing the dynamic function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncIntrinsic
open AsyncFromSync (take finish same assertionEnd)
open GeneratorMeta (World generatorCtor generatorBase generatorProto key Code)
open AsyncConstruct (Tokens lexAll)

-- These script goals differ only in the repeated local name and the
-- matching well-known intrinsic. All syntax must refer to the same one.
def read (name : String) (ts : Tokens) : Option Unit := do
  let ts ← take [.word "var",.word name,.eq,.word "getWellKnownIntrinsicObject",
    .lp,.str ((bytes ("%" ++ name ++ "%")).map Char.toNat),.rp] ts
  let ts ← take (same ++ [.word "isConstructor",.lp,.word name,.rp,.comma,
    .word "true"]) (← finish ts)
  let [] ← finish (← take [.word "new",.word name,.lp,.rp] (← assertionEnd [] ts)) | none
  pure ()

def probe (name : String) (h : World) : Option (Bool × World) := do
  let .object id ← h.read name | none
  guard (h.role id).callable
  if (h.role id).constructible then
    let .object proto ← h.data id (key "prototype") | none
    let (_,t) := h.fresh .plain {prototype := some proto}
    pure (true,t)
  else pure (false,h)

def name := "AsyncGeneratorFunction"

def bindCtor : Option World := do
  let (fn,t) := (AsyncMeta.initial .ctor).generator "" {}
  let v ← t.data fn (key "constructor")
  t.bind name v

def construct (h : World) : Option (Nat × World) := do
  let .object ctor ← h.read name | none
  guard (ctor = generatorCtor ∧ (h.role ctor).constructible = true)
  let .object parent ← h.data ctor (key "prototype") | none
  guard (parent = generatorBase)
  let .executable code ← AsyncConstruct.create .construct [] | none
  pure (h.generator "anonymous" code)

/-- Unlike an ordinary async function, an async generator function has
an own prototype. Neither generated function is itself a constructor. -/
def Result (t : World) (fn : Nat) : Prop :=
  t.parent fn = some (.object generatorBase) ∧
  t.has fn (key "prototype") = some true ∧
  (t.role fn).callable = true ∧ (t.role fn).constructible = false ∧
  ∃ p, t.data fn (key "prototype") = some (.object p) ∧
    fn ≠ p ∧ t.parent p = some (.object generatorProto)

def Success : Prop :=
  ∃ h t fn u, bindCtor = some h ∧ h.read name = some (.object generatorCtor) ∧
    probe name h = some (true,t) ∧ construct t = some (fn,u) ∧ Result u fn

theorem success : Success := by
  refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,_,rfl,by decide,rfl⟩

def Pass (s : Bool) (effective : String) : Prop :=
  ∃ ts, LexedWith lexAll s effective ts ∧ read name ts = some () ∧ Success

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read name ts = some ()) (s : Bool) :
    Pass s (script s src) :=
  ⟨ts,lexedWith lexAll bind comment tokens s,parsed,success⟩

end JsProof.Test262.AsyncIntrinsic

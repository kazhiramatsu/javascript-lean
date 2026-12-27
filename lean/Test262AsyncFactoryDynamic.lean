import Test262AsyncFactoryObject

/-!
CreateDynamicFunction admits string inputs only. Split formal
fragments from the newline-bracketed body before parsing. This client
observes the generated closure's metadata without invoking its body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open Values (Datum Text)
open GeneratorMeta (World V key unpack)
open AsyncConstruct (Entry)

structure Code where
  names : List String
  awaited : Option Nat
  deriving Repr, Lean.ToExpr

def body : AsyncConstruct.Tokens → Option (Option Nat)
  | [] => some none
  | ⟨.word "await",_⟩ :: ⟨.number n,_⟩ :: ts => do
    let [] ← AsyncFromSync.finish ts | none
    pure (some n)
  | _ => none

def names (ts : GeneratorMeta.Tokens) : Option (List String) := do
  let ns ← GeneratorMeta.Dynamic.parameters 12 ts
  guard (ns.all (fun x => x == "a" || x == "b"))
  pure ns

def compile (args : List Datum) : Option Code := do
  let strings ← GeneratorMeta.Dynamic.strings args
  let (formals,source) := GeneratorMeta.Dynamic.partition strings
  let params ← names (← GeneratorMeta.Dynamic.tokenize formals)
  let awaited ← body (← AsyncConstruct.tokenize (10 :: (source ++ [10])))
  pure ⟨params,awaited⟩

theorem separate {args code} (ok : compile args = some code) :
    ∃ ss pt bt, GeneratorMeta.Dynamic.strings args = some ss ∧
      GeneratorMeta.Dynamic.tokenize (GeneratorMeta.Dynamic.partition ss).1 = some pt ∧
      AsyncConstruct.tokenize (10 :: ((GeneratorMeta.Dynamic.partition ss).2 ++ [10])) = some bt ∧
      names pt = some code.names ∧ body bt = some code.awaited := by
  obtain ⟨ss,strings,ok⟩ := unpack ok
  obtain ⟨pt,p,ok⟩ := unpack ok
  obtain ⟨args,n,ok⟩ := unpack ok
  obtain ⟨bt,b,ok⟩ := unpack ok
  obtain ⟨awaited,a,ok⟩ := unpack ok
  cases ok
  exact ⟨ss,pt,bt,strings,p,b,n,a⟩

def enabled (h : World) (id : Nat) : Entry → Bool
  | .call => (h.role id).callable
  | .construct => (h.role id).constructible

def create (h : World) (op : Entry) (args : List Datum) : Option (Nat × World) := do
  let .object id ← h.read "AsyncFunction" | none
  guard (id = ctor ∧ enabled h id op = true)
  let code ← compile args
  let .object parent ← h.data id (key "prototype") | none
  pure (allocate h parent "anonymous" code.names.length)

def literal (h : World) (name : String) : Option World := do
  let (i,t) := allocate h base name 0
  let f ← t.data i (key "constructor")
  t.bind "AsyncFunction" f

theorem literal_binding (helpers : GeneratorMeta.Helpers) (name : String) :
    ∃ h, literal (initial helpers) name = some h ∧ h.read "AsyncFunction" = some (.object ctor) ∧
    ∀ op args, create h op args = (compile args).map
      (fun code => allocate h base "anonymous" code.names.length) := by
  refine ⟨_,rfl,rfl,?_⟩
  intro op args
  cases op <;> change (compile args >>= _) = _
  all_goals cases compile args <;> rfl

/-- isConstructor.js uses Reflect.construct of an empty ordinary
    function with the supplied value as newTarget. The accepted
    intrinsic has an ordinary own object-valued prototype. -/
def helper (h : World) : Option (Bool × World) := do
  let .object id ← h.read "AsyncFunction" | none
  guard (h.role id).callable
  if (h.role id).constructible then
    let .object proto ← h.data id (key "prototype") | none
    let (_,t) := h.fresh .plain {prototype := some proto}
    pure (true,t)
  else pure (false,h)

theorem new_target :
    ∃ h t f u, literal (initial .ctor) "" = some h ∧ helper h = some (true,t) ∧
      create t .construct [] = some (f,u) ∧
      u.parent f = some (.object base) ∧ u.has f (key "prototype") = some false ∧
      (u.role f).constructible = false :=
  ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncFactory

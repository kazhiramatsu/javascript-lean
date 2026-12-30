import Test262HarnessSelfRead
import Test262ResourceMachine

/-!
allowProxyTraps for an omitted label and an absent or ordinary object argument with empty function literal overrides. No actual Proxy is created. The obsolete enumerate slot always gets a fresh thrower.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessProxy
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

abbrev lex := HarnessSelf.lex

def catalog : List (String × String) :=
  [("getPrototypeOf","[[GetPrototypeOf]] trap called"),
   ("setPrototypeOf","[[SetPrototypeOf]] trap called"),
   ("isExtensible","[[IsExtensible]] trap called"),
   ("preventExtensions","[[PreventExtensions]] trap called"),
   ("getOwnPropertyDescriptor","[[GetOwnProperty]] trap called"),
   ("has","[[HasProperty]] trap called"),
   ("get","[[Get]] trap called"),
   ("set","[[Set]] trap called"),
   ("deleteProperty","[[Delete]] trap called"),
   ("defineProperty","[[DefineOwnProperty]] trap called"),
   ("enumerate","[[Enumerate]] trap called: this trap has been removed"),
   ("ownKeys","[[OwnPropertyKeys]] trap called"),
   ("apply","[[Call]] trap called"),
   ("construct","[[Construct]] trap called")]

structure Probe where
  trap : String
  success : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  overrides : Option (List String)
  checks : List Probe
  deriving Repr, Lean.ToExpr

inductive Closure where
  | empty
  | fail (message : String)
  deriving DecidableEq

structure Slot where
  fn : ObjectId
  code : Closure

abbrev Table := List (String × Slot)

def lookup (name : String) : Table → Option Slot
  | [] => none
  | (k,v)::xs => if name = k then some v else lookup name xs

def makeObject (h : World) (xs : Table) : ObjectId × World :=
  h.allocate {prototype := some 0, properties := xs.map (fun ⟨n,v⟩ => TryCatch.field n (.object v.fn))}

def literals (h : World) : List String → World × Table
  | [] => (h,[])
  | k::ks =>
    let (id,t) := h.allocate HarnessSelf.functionObject
    let (u,tail) := literals t ks
    (u,(k,⟨id,.empty⟩)::tail)

def select (name msg : String) (h : World) (overrides : ObjectId) :
    Option (Slot × World) := do
  let fallback := fun _ : Unit =>
    let (id,t) := h.allocate HarnessSelf.functionObject
    some (⟨id,.fail msg⟩,t)
  if name = "enumerate" then return ← fallback ()
  match ← property h (.object overrides) name with
  | .object id => pure (⟨id,.empty⟩,h)
  | .primitive .undef => fallback ()
  | _ => none

theorem removed (msg h id) :
    select "enumerate" msg h id =
      some (⟨h.nodes.length,.fail msg⟩,(h.allocate HarnessSelf.functionObject).2) := by rfl

theorem override {name msg h o fn} (ordinary : name ≠ "enumerate")
    (read : property h (.object o) name = some (.object fn)) :
    select name msg h o = some (⟨fn,.empty⟩,h) := by
  rw [select,ite_eq_right ordinary,read]; rfl

theorem defaulted {name msg h o} (read : property h (.object o) name = some .undef) :
    select name msg h o =
      some (⟨h.nodes.length,.fail msg⟩,(h.allocate HarnessSelf.functionObject).2) := by
  by_cases special : name = "enumerate"
  · subst name; exact removed msg h o
  · rw [select,ite_eq_right special,read]; rfl

def collect (id : ObjectId) (h : World) : List (String × String) → Option (Table × World)
  | [] => some ([],h)
  | (k,v)::xs => do
    let (entry,t) ← select k v h id
    let (tail,u) ← collect id t xs
    pure ((k,entry)::tail,u)

inductive Installed (id : ObjectId) : World → List (String × String) → Table → World → Prop where
  | nil : Installed id h [] [] h
  | cons (chosen : select k v h id = some (entry,t)) (rest : Installed id t xs tail u) :
      Installed id h ((k,v)::xs) ((k,entry)::tail) u

theorem installed {id h xs entries t} (ok : collect id h xs = some (entries,t)) :
    Installed id h xs entries t := by
  induction xs generalizing h entries t with
  | nil => cases ok; exact .nil
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨⟨slot,u⟩,go,last⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tail,w⟩,rest,eq⟩ := Assign.bind_some_iff.mp last
    cases eq
    exact .cons go (ih rest)

structure Setup where
  receiver : ObjectId
  input : ObjectId
  table : Table

def prepare (strict : Bool) (overrides : Option (List String)) : Option (Setup × World) := do
  let (h,slots) := literals HarnessSelf.initial (overrides.getD [])
  let (o,h) := makeObject h slots
  let h ← if overrides.isSome then HarnessSelf.declare strict "overrides" (.object o) h else some h
  let (entries,h) ← collect o h catalog
  let (r,h) := makeObject h entries
  let t ← HarnessSelf.declare strict "traps" (.object r) h
  pure (⟨r,o,entries⟩,t)

end JsProof.Test262.HarnessProxy

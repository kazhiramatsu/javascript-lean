import Test262DynamicOptionDispatch
import Test262ModuleJSONData
import Test262LiveCertificate

/-!
An isolated graph with one supplied dependency. Only the two designated same-directory names are admitted to handle the numeric initial character. Parse the complete numeric JSON value or JavaScript default declaration. Execute the fresh default binding once and require the actual namespace read to return its value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Values
open Objects.Assign (bind_some_iff)
open Modules (File Format)

def format (f : File) : Option Format :=
  if f.name = "./2nd-param_FIXTURE.js" then some .javascript
  else if f.name = "./2nd-param_FIXTURE.json" then some .json
  else none

def js (source : String) : Option Number := do
  let [⟨.word "export",_⟩,⟨.word "default",_⟩,⟨.number n,_⟩,⟨.semi,_⟩]
    ← Modules.tokenizeModule source | none
  return Number.ofNat n

def number (source : String) : Format → Option Number
  | .javascript => js source
  | .json => do
    let (.primitive (.number n),_) ← ModuleJSON.Data.parse ModuleJSON.Data.initial source | none
    return n

def sourceCode (name : String) (n : Number) : ModuleLive.UnitSource :=
  ⟨name,[.declaration "*default*" (.lexical true (.literal (.number n))),
    .publish "*default*" "default"]⟩

def database (kind : Format) (src : ModuleLive.UnitSource) : Modules.Table :=
  match kind with
  | .javascript => ModuleLive.database [src]
  | .json => [(src.name,.valid Modules.JSON.synthetic)]

structure Namespace where
  format : Format
  number : Number
  env : ModuleLive.Env
  deriving Repr

def load (dep : File) : Option Namespace := do
  let kind ← format dep
  let n ← number dep.source kind
  let src := sourceCode dep.name n
  let db := database kind src
  guard (decide (Modules.link db dep.name = some .ready))
  guard (decide (ModuleLive.lookup db dep.name "then" = some .absent))
  let before ← ModuleLive.instantiate db [src]
  let after ← ModuleLive.run db before [src]
  guard (decide (ModuleLive.readExport db after dep.name "default" = some (.value (.scalar (.number n)))))
  return ⟨kind,n,after⟩

def Namespace.src (m : Namespace) (f : File) := sourceCode f.name m.number
def Namespace.db (m : Namespace) (f : File) := database m.format (m.src f)

structure Loaded (dep : File) (m : Namespace) : Prop where
  name : format dep = some m.format
  raw : number dep.source m.format = some m.number
  link : Modules.Links (m.db dep) dep.name .ready
  noThen : ModuleLive.lookup (m.db dep) dep.name "then" = some .absent
  executed : ∃ start, ModuleLive.instantiate (m.db dep) [m.src dep] = some start ∧
    ModuleLive.Runs (m.db dep) start [m.src dep] m.env
  value : ModuleLive.readExport (m.db dep) m.env dep.name "default" =
    some (.value (.scalar (.number m.number)))

theorem loaded {dep m} (h : load dep = some m) : Loaded dep m := by
  unfold load at h
  obtain ⟨kind,matched,h⟩ := bind_some_iff.mp h
  obtain ⟨n,read,h⟩ := bind_some_iff.mp h
  obtain ⟨_,linked,h⟩ := bind_some_iff.mp h
  obtain ⟨_,absent,h⟩ := bind_some_iff.mp h
  obtain ⟨start,initialized,h⟩ := bind_some_iff.mp h
  obtain ⟨after,ran,h⟩ := bind_some_iff.mp h
  obtain ⟨_,answer,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨matched,read,Modules.link_sound (of_decide_eq_true (ModuleTree.allowed linked)),
    of_decide_eq_true (ModuleTree.allowed absent),⟨start,initialized,ModuleLive.runs ran⟩,
    of_decide_eq_true (ModuleTree.allowed answer)⟩

end JsProof.Test262.DynamicOption.Load

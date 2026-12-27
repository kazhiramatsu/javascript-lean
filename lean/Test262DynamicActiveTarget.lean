import Test262DynamicActiveRequest
import Test262ModuleDynamicLoad

/-!
The host supplies exactly one relative JavaScript dependency with no module tokens. The link and execution are checked against the supplied source. A separate ResolveExport derivation rules out a callable then export before the namespace is sent to the promise's resolver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
open Modules (File Table)

def host (source dep : File) : ModuleDynamic.Host := ⟨source.name,none,[dep]⟩

def noThen (dep : File) : Modules.Goal :=
  .query [] ⟨dep.name,"then"⟩

def loaded (dep : File) : Modules.Result := ⟨[.started dep.name],none⟩

def target (source dep : File) : Bool :=
  (host source dep).valid dep.name &&
  decide (Modules.tokenizeModule dep.source = some []) &&
  match Modules.table [dep] with
  | none => false
  | some db =>
    decide (Modules.importModule db source.name {name := dep.name} = some (loaded dep)) &&
    decide (Modules.resolve db 2 (noThen dep) = some .absent)

structure Available (source dep : File) : Prop where
  valid : (host source dep).valid dep.name = true
  empty : Runtime.Lex.Scanned false true (bytes dep.source) []
  evaluation : ∃ db code, Modules.table [dep] = some db ∧
    Modules.Links db dep.name .ready ∧
    Modules.leaf db {name := dep.name} true = some code ∧
    Modules.Executes (fun _ => none) code (loaded dep) ∧
    Modules.Resolves db (noThen dep) .absent

theorem available {source dep : File} (ok : target source dep = true) :
    Available source dep := by
  rw [target,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨valid,read⟩,ok⟩ := ok
  refine ⟨valid,Modules.tokenized (of_decide_eq_true read),?_⟩
  cases got : Modules.table [dep] with
  | none => rw [got] at ok; cases ok
  | some db =>
    rw [got] at ok
    change (_ && _) = true at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨ready,code,leaf,run⟩ := Modules.imported (of_decide_eq_true ok.1)
    exact ⟨db,code,rfl,ready,leaf,run,Modules.resolve_sound (of_decide_eq_true ok.2)⟩

end JsProof.Test262.DynamicActive

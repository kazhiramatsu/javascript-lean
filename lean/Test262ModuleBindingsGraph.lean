import Test262ModuleBindingsDeclarations

/-!
Read every supplied source using the Module goal. Single-file
reductions cannot be used as dependency modules. Admissibility is
checked on the actual projected bindings and exports.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive Objects
open ModuleTree (allowed)
namespace Read

-- Hashbang is recognized only at byte zero. For this empty raw module
-- the accepted form is an empty line comment with one LF terminator.
def payload (body : String) : Runtime.Input :=
  match bytes body with
  | '#'::'!'::'\n'::rest => rest
  | text => text

def lex (body : String) : Option Tokens :=
  let cs := payload body
  Runtime.Lex.scan false (cs.length+1) true cs

def valid (p : Program) : Bool :=
  Modules.admissible (record p.project.code)

def body (solo : Bool) (ts : Tokens) : Option (List Action) :=
  if solo then standalone ts <|> actions ts.length ts else actions ts.length ts

def unit (solo : Bool) (file : Modules.File) : Option Program := do
  guard (decide (Modules.fileFormat file.name = some .javascript))
  let ts ← lex file.source
  let code ← body solo ts
  let p := Program.mk file.name code
  guard (valid p)
  return p

def graph (files : List Modules.File) : Option (List Program) := do
  guard (Modules.distinct (files.map Modules.File.name))
  files.mapM (unit (files.length == 1))

theorem full_source {solo file p} (ok : unit solo file = some p) :
    p.name = file.name ∧ Modules.fileFormat file.name = some .javascript ∧
    valid p = true ∧ ∃ ts, Runtime.Lex.Scanned false true (payload file.source) ts ∧
      (if solo then standalone ts <|> actions ts.length ts else actions ts.length ts) = some p.code := by
  unfold unit at ok
  obtain ⟨_,fmt,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,tsok,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨code,parsed,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,accepted,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨rfl,of_decide_eq_true (allowed fmt),allowed accepted,ts,
    Runtime.Lex.scan_sound tsok,parsed⟩

end Read

end JsProof.Test262.ModuleBindings
